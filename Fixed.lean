import Std

/-!
# A fixed point of rounded conjugate gradients, Lean 4.19.0, no Mathlib

`frozen` is the theorem of the paper for every binary precision p ≥ 7: unrestarted conjugate
gradients on the stored 8 by 8 system reaches the state `target p` after one step and stays
there in every later step. Both divisors are positive in every step. Every single
multiply-add may be fused or separate, and the choice may change from step to step.

* The definitions up to `target` are the algorithm. Everything after them is proof.
* `rn_nearest`, `rn_canon`: `rn` rounds to nearest, ties to even, among all p-bit numbers.
* `matrix_values`, `start_values`, `target_values`: the stored data are exactly the numbers
  in the paper, no entry is changed by rounding.
* `symmetric`, `positive_definite`, `square_completion`: the matrix is positive definite, for
  integer vectors. The identity of `square_completion` extends this to real vectors on paper.
* `true_residual`: b - A x for the frozen x.
* `negative6`: at p = 6 the second curvature is negative for every choice of fusion.
* `cert7`, `cert24`, `cert53`: the two steps evaluated by the kernel, without the general proof.

Exponents are unbounded, so overflow and underflow are excluded.
No sorry, no native_decide, no axiom of our own.
-/

namespace FixedCG
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Floor of the binary logarithm of a positive number, with explicit fuel, so that the
    kernel can evaluate it (`Nat.log2` does not reduce in Lean 4.19.0). -/
def lgAux : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, a => if a < 2 then 0 else lgAux f (a/2) + 1

def lg (a : Nat) : Nat := lgAux a a

/-- 2^k for k ≥ 0 and 1 for k < 0. -/
def up (k : Int) : Nat := 2 ^ k.toNat

/-- The integer k with 2^k ≤ a/d < 2^(k+1). -/
def binade (a d : Nat) : Int :=
  let j := (lg a : Int) - (lg d : Int)
  if a * up (-j) < d * up j then j - 1 else j

/-- The integer nearest to u/v. A tie goes to the even neighbour. -/
def rhe (u v : Nat) : Nat :=
  if 2 * (u % v) > v ∨ (2 * (u % v) = v ∧ u / v % 2 = 1) then u / v + 1 else u / v

/-- A pair (m,e) stands for m * 2^e. The exponent is not bounded. -/
structure Bin where
  m : Int
  e : Int
deriving DecidableEq, Repr

/-- Round the rational n/d * 2^e to p significant bits, nearest, ties to even.
    The case d = 0 only makes the function total. -/
def rn (p : Nat) (n : Int) (d : Nat) (e : Int) : Bin :=
  if n = 0 ∨ d = 0 then ⟨0,0⟩ else
  let h := binade n.natAbs d + 1 - p
  let w := rhe (n.natAbs * up (-h)) (d * up h)
  let w' := if w = 2^p then 2^(p-1) else w
  let h' := if w = 2^p then h + 1 else h
  ⟨if n < 0 then -(w' : Int) else w', e + h'⟩

/-! Operations. Every one of them rounds an exact value once. -/
def num (p : Nat) (m : Int) : Bin := rn p m 1 0
def neg (x : Bin) : Bin := ⟨-x.m, x.e⟩
/-- F(x + y) -/
def add (p : Nat) (x y : Bin) : Bin :=
  let e := min x.e y.e
  rn p (x.m * 2^(x.e-e).toNat + y.m * 2^(y.e-e).toNat) 1 e
/-- F(x * y) -/
def mul (p : Nat) (x y : Bin) : Bin := rn p (x.m * y.m) 1 (x.e + y.e)
/-- F(s + a * b), fused -/
def fma (p : Nat) (s a b : Bin) : Bin :=
  let e := min s.e (a.e + b.e)
  rn p (s.m * 2^(s.e-e).toNat + a.m * b.m * 2^(a.e+b.e-e).toNat) 1 e
/-- F(x / y) -/
def div (p : Nat) (x y : Bin) : Bin :=
  rn p (if y.m < 0 then -x.m else x.m) y.m.natAbs (x.e - y.e)
/-- The update s + a * b, fused if c is true, otherwise F(s + F(a * b)). -/
def upd (p : Nat) (c : Bool) (s a b : Bin) : Bin :=
  if c then fma p s a b else add p s (mul p a b)

abbrev Vec := List Bin

/-- Accumulation in increasing index order, beginning with s at index i. -/
def dotFrom (p : Nat) (c : Nat → Bool) : Nat → Bin → Vec → Vec → Bin
  | i, s, a::x, b::y => dotFrom p c (i+1) (upd p (c i) s a b) x y
  | _, s, _, _ => s

def dot (p : Nat) (c : Nat → Bool) (x y : Vec) : Bin := dotFrom p c 0 ⟨0,0⟩ x y

def mulVec (p : Nat) (c : Nat → Nat → Bool) : Nat → List Vec → Vec → Vec
  | i, row::A, h => dot p (c i) row h :: mulVec p c (i+1) A h
  | _, [], _ => []

/-- The vector x + a * y, one update for each coordinate. -/
def axpy (p : Nat) (c : Nat → Bool) : Nat → Vec → Bin → Vec → Vec
  | i, u::x, a, v::y => upd p (c i) u a v :: axpy p c (i+1) x a y
  | _, _, _, _ => []

/-- The stored matrix. The entry e is (5t+16)/(128t²) and d is 1/(64t²), t = 2^p. -/
def matrix (p : Nat) : List Vec :=
  let t : Nat := 2^p
  let e := rn p (5*t+16 : Nat) (128*(t*t)) 0
  let d := rn p 1 (64*(t*t)) 0
  let z := num p 0
  let n := fun m => num p m
  [[n 3,    n (-2), n (-1), z,      z,      z,      z,      e],
   [n (-2), n 2,    z,      z,      z,      z,      z,      z],
   [n (-1), z,      n 2,    n (-1), z,      z,      z,      neg e],
   [z,      z,      n (-1), n 2,    n (-1), z,      z,      d],
   [z,      z,      z,      n (-1), n 2,    n (-1), z,      z],
   [z,      z,      z,      z,      n (-1), n 2,    n (-1), z],
   [z,      z,      z,      z,      z,      n (-1), n 2,    n (-1)],
   [e,      z,      neg e,  d,      z,      z,      n (-1), n 1]]

/-- For every multiply-add of one step: fused (true) or separate (false). -/
structure Choice where
  q : Nat → Nat → Bool   -- A h, row and column
  D : Nat → Bool         -- h·q
  x : Nat → Bool
  r : Nat → Bool
  n : Nat → Bool         -- r'·r'
  h : Nat → Bool

structure State where
  x : Vec
  r : Vec
  h : Vec
  rho : Bin
deriving DecidableEq

/-- The right side b, eight ones. -/
def rhs (p : Nat) : Vec := List.replicate 8 (num p 1)

/-- x = 0, r = h = b, rho = r·r. -/
def start (p : Nat) (c : Nat → Bool) : State :=
  ⟨List.replicate 8 (num p 0), rhs p, rhs p, dot p c (rhs p) (rhs p)⟩

def prod (p : Nat) (c : Choice) (s : State) : Vec := mulVec p c.q 0 (matrix p) s.h
/-- The computed denominator D = h·(A h). -/
def curvature (p : Nat) (c : Choice) (s : State) : Bin := dot p c.D s.h (prod p c s)

/-- One step of conjugate gradients, unrestarted, with the recursive residual. -/
def step (p : Nat) (c : Choice) (s : State) : State :=
  let q := prod p c s
  let α := div p s.rho (curvature p c s)
  let x := axpy p c.x 0 s.x α s.h
  let r := axpy p c.r 0 s.r (neg α) q
  let rho := dot p c.n r r
  let β := div p rho s.rho
  let h := axpy p c.h 0 r β s.h
  ⟨x, r, h, rho⟩

/-- The state after n steps. The choices may differ from step to step. -/
def run (p : Nat) (c0 : Nat → Bool) (c : Nat → Choice) : Nat → State
  | 0 => start p c0
  | n+1 => step p (c n) (run p c0 c n)

/-- The state of the theorem. -/
def target (p : Nat) : State :=
  let t : Int := 2^p
  let R := 20*t + 64
  let P := 100*(t*t) + 640*t
  ⟨List.replicate 8 (num p (512*(t*t))),
   [num p (-R), num p 1, num p R, num p (-7), num p 1, num p 1, num p 1, num p 1],
   List.replicate 8 (num p P), num p (8*P)⟩

theorem two_pos (n : Nat) : 0 < 2^n := Nat.pow_pos (by decide)
theorem itwo_pos (n : Nat) : (0:Int) < 2^n := Int.pow_pos (by decide)

theorem icast_pow (n : Nat) : ((2^n : Nat) : Int) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Int.pow_succ, ← ih]; rfl

theorem ipow_add (a b : Nat) : (2:Int)^(a+b) = 2^a * 2^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

theorem lgAux_spec : ∀ f a : Nat, 0 < a → a ≤ f → 2^(lgAux f a) ≤ a ∧ a < 2^(lgAux f a + 1)
  | 0, a, h, h' => by omega
  | f+1, a, h, h' => by
    unfold lgAux
    split
    · simp; omega
    · have := lgAux_spec f (a/2) (by omega) (by omega)
      have e1 := Nat.pow_succ (n := 2) (m := lgAux f (a/2))
      have e2 := Nat.pow_succ (n := 2) (m := lgAux f (a/2) + 1)
      omega

theorem lg_spec (a : Nat) (h : 0 < a) : 2^(lg a) ≤ a ∧ a < 2^(lg a + 1) :=
  lgAux_spec a a h (Nat.le_refl a)

theorem pow_lt_cancel {a b : Nat} (h : 2^a < 2^b) : a < b :=
  (Nat.pow_lt_pow_iff_right (by decide)).1 h

theorem lg_unique (a k : Nat) (h1 : 2^k ≤ a) (h2 : a < 2^(k+1)) : lg a = k := by
  have h := lg_spec a (by have := two_pos k; omega)
  have a1 := pow_lt_cancel (Nat.lt_of_le_of_lt h.1 h2)
  have a2 := pow_lt_cancel (Nat.lt_of_le_of_lt h1 h.2)
  omega

theorem up_split (k : Int) (A B : Nat) (h : (A:Int) = B + k) :
    ∃ c, 0 < c ∧ 2^A = up k * c ∧ 2^B = up (-k) * c := by
  unfold up
  by_cases hk : 0 ≤ k
  · refine ⟨2^B, two_pos _, ?_, ?_⟩
    · rw [← Nat.pow_add]; congr 1; omega
    · have : (-k).toNat = 0 := by omega
      rw [this]; simp
  · refine ⟨2^A, two_pos _, ?_, ?_⟩
    · have : k.toNat = 0 := by omega
      rw [this]; simp
    · rw [← Nat.pow_add]; congr 1; omega

theorem binade_spec (a d : Nat) (ha : 0 < a) (hd : 0 < d) (A B : Nat)
    (h : (A:Int) = B + binade a d) : d * 2^A ≤ a * 2^B ∧ a * 2^B < 2 * (d * 2^A) := by
  have la := lg_spec a ha
  have ld := lg_spec d hd
  -- comparison at one pair of exponents
  have key : ∀ (k : Int) (C D : Nat), (C:Int) = D + k → ((a * up (-k) < d * up k) ↔ a * 2^D < d * 2^C) := by
    intro k C D hk
    obtain ⟨c, hc, e1, e2⟩ := up_split k C D hk
    rw [e1, e2, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact (Nat.mul_lt_mul_right hc).symm
  -- transport between pairs
  have move : ∀ (C D : Nat) (x y : Nat), C + B = A + D → (x * 2^C ≤ y * 2^D ↔ x * 2^A ≤ y * 2^B) := by
    intro C D x y hh
    have p1 : x * 2^C * 2^B = x * 2^A * 2^D := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, hh]
    constructor
    · intro l
      have := Nat.mul_le_mul_right (2^B) l
      rw [p1, Nat.mul_right_comm y (2^D)] at this
      exact Nat.le_of_mul_le_mul_right this (two_pos D)
    · intro l
      have := Nat.mul_le_mul_right (2^D) l
      rw [← p1, Nat.mul_right_comm y (2^B)] at this
      exact Nat.le_of_mul_le_mul_right this (two_pos B)
  have pa := Nat.pow_succ (n := 2) (m := lg a)
  have pd := Nat.pow_succ (n := 2) (m := lg d)
  have q1 : d * 2^(lg a) < 2 * (a * 2^(lg d)) := by
    calc d * 2^(lg a) < 2^(lg d + 1) * 2^(lg a) := (Nat.mul_lt_mul_right (two_pos _)).2 ld.2
      _ = 2 * (2^(lg a) * 2^(lg d)) := by rw [pd]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ la.1)
  have q2 : a * 2^(lg d) < 2 * (d * 2^(lg a)) := by
    calc a * 2^(lg d) < 2^(lg a + 1) * 2^(lg d) := (Nat.mul_lt_mul_right (two_pos _)).2 la.2
      _ = 2 * (2^(lg d) * 2^(lg a)) := by rw [pa]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ld.1)
  have kj := key ((lg a : Int) - lg d) (lg a) (lg d) (by omega)
  have b1 : ∀ x y n : Nat, x * 2^(n+1) = 2 * (x * 2^n) := by
    intro x y n; rw [Nat.pow_succ]; ac_rfl
  unfold binade at h
  simp only at h
  split at h
  · rename_i hc
    have hc := kj.1 hc
    have m1 := move (lg a) (lg d + 1) d a (by omega)
    have m2 := move (lg a) (lg d + 1) d a (by omega)
    have t1 : d * 2^A ≤ a * 2^B := m1.1 (by rw [b1 a 0]; omega)
    refine ⟨t1, ?_⟩
    -- a*2^B < d*2^(A+1)
    apply Nat.lt_of_not_le
    intro l
    have m3 := move (lg a) (lg d + 1) (2*d) a (by omega)
    have := m3.2 (by rw [Nat.mul_assoc]; exact l)
    rw [b1 a 0, Nat.mul_assoc] at this
    omega
  · rename_i hc
    have hc : ¬ _ := fun x => hc (kj.2 x)
    have m1 := move (lg a) (lg d) d a (by omega)
    refine ⟨m1.1 (by omega), ?_⟩
    apply Nat.lt_of_not_le
    intro l
    have m3 := move (lg a) (lg d) (2*d) a (by omega)
    have := m3.2 (by rw [Nat.mul_assoc]; exact l)
    rw [Nat.mul_assoc] at this
    omega

theorem rhe_scale (u v c : Nat) (hc : 0 < c) : rhe (u*c) (v*c) = rhe u v := by
  unfold rhe
  rw [Nat.mul_div_mul_right _ _ hc, Nat.mul_mod_mul_right, ← Nat.mul_assoc]
  have h1 : (2 * (u % v) * c > v * c) ↔ (2 * (u % v) > v) := Nat.mul_lt_mul_right hc
  have h2 : (2 * (u % v) * c = v * c) ↔ (2 * (u % v) = v) := ⟨fun e => Nat.eq_of_mul_eq_mul_right hc e, fun e => by rw [e]⟩
  simp only [h1, h2]

theorem rhe_congr (u v u' v' : Nat) (hv : 0 < v) (hv' : 0 < v') (h : u * v' = u' * v) :
    rhe u v = rhe u' v' := by
  rw [← rhe_scale u v v' hv', ← rhe_scale u' v' v hv, h, Nat.mul_comm v v']

theorem rhe_exact (q v : Nat) (hv : 0 < v) : rhe (q*v) v = q := by
  unfold rhe
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hv]
  simp; omega

/-- Nearest, and even in case of a tie. -/
theorem rhe_spec (u v : Nat) (hv : 0 < v) :
    2 * (rhe u v * v) ≤ 2 * u + v ∧ 2 * u ≤ 2 * (rhe u v * v) + v ∧
    ((2 * (rhe u v * v) = 2 * u + v ∨ 2 * u = 2 * (rhe u v * v) + v) → rhe u v % 2 = 0) := by
  have e := Nat.div_add_mod u v
  have l := Nat.mod_lt u hv
  have c : u / v * v = v * (u / v) := Nat.mul_comm _ _
  unfold rhe
  split
  · have := Nat.add_mul (u/v) 1 v
    omega
  · omega

theorem rhe_unique (u v m : Nat) (hv : 0 < v) (h1 : 2 * (m * v) < 2 * u + v) (h2 : 2 * u < 2 * (m * v) + v) :
    rhe u v = m := by
  have s := rhe_spec u v hv
  rcases Nat.lt_trichotomy (rhe u v) m with h | h | h
  · have := Nat.mul_le_mul_right v (Nat.succ_le_of_lt h)
    have e := Nat.succ_mul (rhe u v) v
    omega
  · exact h
  · have := Nat.mul_le_mul_right v (Nat.succ_le_of_lt h)
    have e := Nat.succ_mul m v
    omega

theorem rhe_le (u v M : Nat) (hv : 0 < v) (h : u ≤ M * v) : rhe u v ≤ M := by
  apply Nat.le_of_not_lt
  intro l
  have s := rhe_spec u v hv
  have := Nat.mul_le_mul_right v (Nat.succ_le_of_lt l)
  have e := Nat.succ_mul M v
  omega

theorem le_rhe (u v M : Nat) (hv : 0 < v) (h : M * v ≤ u) : M ≤ rhe u v := by
  apply Nat.le_of_not_lt
  intro l
  have s := rhe_spec u v hv
  have := Nat.mul_le_mul_right v (Nat.succ_le_of_lt l)
  have e := Nat.succ_mul (rhe u v) v
  omega

/-- The scaled quotient lies in [2^(p-1), 2^p). -/
theorem normal (p a d : Nat) (hp : 1 ≤ p) (ha : 0 < a) (hd : 0 < d) (h : Int)
    (hh : h = binade a d + 1 - p) :
    0 < d * up h ∧ 2^(p-1) * (d * up h) ≤ a * up (-h) ∧ a * up (-h) < 2^p * (d * up h) := by
  have up0 : ∀ k, 0 < up k := fun k => two_pos _
  let B := h.natAbs + p
  let A := (B + h).toNat
  have hA : (A:Int) = B + h := by omega
  obtain ⟨c, hc, e1, e2⟩ := up_split h A B hA
  have s := binade_spec a d ha hd (A + (p-1)) B (by omega)
  have pp : 2^p = 2 * 2^(p-1) := by
    have : p = (p-1)+1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    omega
  rw [Nat.pow_add, e1, e2] at s
  have r1 : d * (up h * c * 2^(p-1)) = 2^(p-1) * (d * up h) * c := by ac_rfl
  have r2 : a * (up (-h) * c) = a * up (-h) * c := by ac_rfl
  rw [r1, r2, ← Nat.mul_assoc 2] at s
  refine ⟨Nat.mul_pos hd (up0 _), Nat.le_of_mul_le_mul_right s.1 hc, ?_⟩
  rw [pp, Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right (a := c) (by simpa [Nat.mul_assoc] using s.2)

/-! Rounding of integers. For an integer c this is the same function as `rn`, see `V_rn`. -/
def rzn (p a : Nat) : Nat :=
  if a < 2^p then a else rhe a (2^(lg a + 1 - p)) * 2^(lg a + 1 - p)

def rz (p : Nat) (c : Int) : Int :=
  if c < 0 then -(rzn p c.natAbs : Int) else rzn p c.natAbs

/-- x = n * 2^(-K), written without negative powers. -/
def V (K : Int) (x : Bin) (n : Int) : Prop :=
  ∀ A B : Nat, (A:Int) = B + (x.e + K) → x.m * 2^A = n * 2^B

theorem V.mk {K : Int} {x : Bin} {n : Int} (A B : Nat) (h : (A:Int) = B + (x.e + K))
    (e : x.m * 2^A = n * 2^B) : V K x n := by
  intro C D h'
  have hh : C + B = A + D := by omega
  have p1 : x.m * 2^C * 2^B = x.m * 2^A * 2^D := by
    rw [Int.mul_assoc, Int.mul_assoc, ← ipow_add, ← ipow_add, hh]
  rw [e, Int.mul_right_comm n] at p1
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (itwo_pos B)) p1

theorem V.scale {K : Int} {x : Bin} {n : Int} (h : V K x n) (j : Nat) : V (K+j) x (n * 2^j) := by
  let B := (x.e + K + j).natAbs
  have e := h ((B + (x.e + K + j)).toNat) (B + j) (by omega)
  refine V.mk ((B + (x.e + K + j)).toNat) B (by omega) ?_
  rw [e, ipow_add]; ac_rfl

theorem V.zero (K : Int) : V K ⟨0,0⟩ 0 := by intro A B h; simp

/-- Normalised p-bit numbers. -/
def Canon (p : Nat) (x : Bin) : Prop :=
  x = ⟨0,0⟩ ∨ (2^(p-1) ≤ x.m.natAbs ∧ x.m.natAbs < 2^p)

theorem rn_V (p : Nat) (hp : 1 ≤ p) (n : Int) (d : Nat) (hd : 0 < d) (e K c : Int) (A B : Nat)
    (hAB : (A:Int) = B + (e + K)) (h : n * 2^A = c * d * 2^B) :
    V K (rn p n d e) (rz p c) := by
  by_cases hn : n = 0
  · subst hn
    have : c = 0 := by
      rw [Int.zero_mul] at h
      have hB := itwo_pos B
      rcases Int.mul_eq_zero.1 h.symm with h | h
      · rcases Int.mul_eq_zero.1 h with h | h
        · exact h
        · omega
      · omega
    subst this
    simp [rn, rz, rzn, two_pos]
    exact V.zero K
  have ha : 0 < n.natAbs := by omega
  have habs : n.natAbs * 2^A = c.natAbs * d * 2^B := by
    have := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, ← icast_pow, ← icast_pow] at this
    simpa using this
  have hsgn : (n < 0) ↔ (c < 0) := by
    have hA := itwo_pos A
    have hB := itwo_pos B
    have hd' : (0:Int) < d := by omega
    constructor
    · intro l
      apply Int.lt_of_not_ge; intro g
      have := Int.mul_neg_of_neg_of_pos l hA
      have := Int.mul_nonneg (Int.mul_nonneg g (Int.le_of_lt hd')) (Int.le_of_lt hB)
      omega
    · intro l
      apply Int.lt_of_not_ge; intro g
      have := Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_neg_of_pos l hd') hB
      have := Int.mul_nonneg g (Int.le_of_lt hA)
      omega
  have hb : 0 < c.natAbs := by
    apply Nat.pos_of_ne_zero; intro z
    rw [z, Nat.zero_mul, Nat.zero_mul] at habs
    have := two_pos A
    rcases Nat.mul_eq_zero.1 habs with h | h <;> omega
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 = binade n.natAbs d + 1 - (p:Int) := ⟨_, rfl⟩
  have nn := normal p n.natAbs d hp ha hd h0 hh0
  obtain ⟨B1, hB1⟩ : ∃ B1 : Nat, B1 = h0.natAbs := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : Nat, A1 = (B1 + h0).toNat := ⟨_, rfl⟩
  obtain ⟨g, hg, e1, e2⟩ := up_split h0 A1 B1 (by omega)
  unfold rn
  rw [if_neg (show ¬(n = 0 ∨ d = 0) by omega)]
  simp only [← hh0]
  generalize hu : n.natAbs * up (-h0) = u at *
  generalize hv : d * up h0 = v at *
  generalize hbb : c.natAbs = b at *
  -- u / v = b / 2^(h0+e+K)
  have rel : u * 2^(A+A1) = b * v * 2^(B+B1) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc u * 2^(A+A1) * g = (n.natAbs * 2^A) * (up (-h0) * g) * 2^A1 := by
          rw [← hu, Nat.pow_add]; ac_rfl
      _ = (b * d * 2^B) * 2^B1 * (up h0 * g) := by rw [habs, ← e2, e1]
      _ = b * v * 2^(B+B1) * g := by rw [← hv, Nat.pow_add]; ac_rfl
  -- the value of the result before the sign
  have wle := rhe_le u v (2^p) nn.1 (Nat.le_of_lt nn.2.2)
  have core : ∀ C D : Nat, (C:Int) = D + (h0 + e + K) → rhe u v * 2^C = rzn p b * 2^D := by
    intro C D hCD
    by_cases hH : 0 ≤ h0 + e + K
    · obtain ⟨H, hH⟩ : ∃ H : Nat, (H:Int) = h0 + e + K := ⟨(h0+e+K).toNat, by omega⟩
      have r2 : u * 2^H = b * v := by
        apply Nat.eq_of_mul_eq_mul_right (two_pos (B+B1))
        rw [← rel, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      have r3 : rhe u v = rhe b (2^H) := rhe_congr _ _ _ _ nn.1 (two_pos H) r2
      have l1 : 2^(p-1) * 2^H ≤ b := by
        apply Nat.le_of_mul_le_mul_right _ nn.1
        rw [← r2, Nat.mul_right_comm]
        exact Nat.mul_le_mul_right _ nn.2.1
      have l2 : b < 2^p * 2^H := by
        apply Nat.lt_of_mul_lt_mul_right (a := v)
        rw [← r2, Nat.mul_right_comm]
        exact Nat.mul_lt_mul_of_pos_right nn.2.2 (two_pos H)
      have hl : lg b = H + p - 1 := by
        apply lg_unique
        · rw [← Nat.pow_add] at l1
          have : H + p - 1 = p - 1 + H := by omega
          rwa [this]
        · rw [← Nat.pow_add] at l2
          have : H + p - 1 + 1 = p + H := by omega
          rwa [this]
      have hC : C = D + H := by omega
      have : rzn p b = rhe b (2^H) * 2^H := by
        unfold rzn
        have e3 : lg b + 1 - p = H := by omega
        rw [e3]
        split
        · have : H = 0 := by
            have := pow_lt_cancel (a := p - 1 + H) (b := p) (by rw [Nat.pow_add]; omega)
            omega
          subst this
          have := rhe_exact b 1 (by decide)
          simp at this
          simp [this]
        · rfl
      rw [this, r3, hC, Nat.pow_add]; ac_rfl
    · obtain ⟨H, hH⟩ : ∃ H : Nat, (H:Int) = -(h0 + e + K) := ⟨(-(h0+e+K)).toNat, by omega⟩
      have r2 : u = b * 2^H * v := by
        apply Nat.eq_of_mul_eq_mul_right (two_pos (A+A1))
        have : B + B1 = H + (A + A1) := by omega
        rw [rel, this, Nat.pow_add]; ac_rfl
      have r3 : rhe u v = b * 2^H := by rw [r2]; exact rhe_exact _ _ nn.1
      have l2 : b < 2^p := by
        have : b * 2^H < 2^p := by
          apply Nat.lt_of_mul_lt_mul_right (a := v)
          rw [← r2]; exact nn.2.2
        have := Nat.mul_le_mul_left b (two_pos H)
        omega
      have hD : D = H + C := by omega
      rw [r3, hD, rzn, if_pos l2, Nat.pow_add]; ac_rfl
  -- the renormalisation does not change the value
  have core2 : ∀ C D : Nat, (C:Int) = D + ((e + (if rhe u v = 2^p then h0 + 1 else h0)) + K) →
      (if rhe u v = 2^p then 2^(p-1) else rhe u v) * 2^C = rzn p b * 2^D := by
    intro C D hCD
    split
    · rename_i hw
      rw [if_pos hw] at hCD
      have q := core C (D+1) (by omega)
      have pp : 2^p = 2 * 2^(p-1) := by
        have : p = (p-1)+1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
        omega
      rw [hw, pp, Nat.pow_succ] at q
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
      rw [Nat.mul_assoc (rzn p b), ← q]; ac_rfl
    · rename_i hw
      rw [if_neg hw] at hCD
      exact core C D (by omega)
  intro C D hCD
  have q := congrArg (Nat.cast (R := Int)) (core2 C D hCD)
  rw [Int.natCast_mul, Int.natCast_mul, icast_pow, icast_pow] at q
  unfold rz
  by_cases hs : n < 0
  · rw [if_pos (hsgn.1 hs), hbb]
    simp only [if_pos hs]
    rw [Int.neg_mul, q, Int.neg_mul]
  · rw [if_neg (fun x => hs (hsgn.2 x)), hbb]
    simp only [if_neg hs]
    exact q

theorem rn_canon (p : Nat) (hp : 1 ≤ p) (n : Int) (d : Nat) (e : Int) : Canon p (rn p n d e) := by
  unfold rn
  split
  · exact Or.inl rfl
  · rename_i hh
    right
    have nn := normal p n.natAbs d hp (by omega) (by omega) _ rfl
    have w1 := rhe_le _ _ (2^p) nn.1 (Nat.le_of_lt nn.2.2)
    have w2 := le_rhe _ _ (2^(p-1)) nn.1 nn.2.1
    have pp : 2^p = 2 * 2^(p-1) := by
      have : p = (p-1)+1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
      omega
    have := two_pos (p-1)
    simp only
    generalize rhe _ _ = w at *
    split <;> split <;> omega

/-- Two normalised numbers of equal value are equal. -/
theorem canon_ext {p : Nat} {x y : Bin} {K n : Int} (cx : Canon p x) (cy : Canon p y)
    (hx : V K x n) (hy : V K y n) (hp : 1 ≤ p) : x = y := by
  have pp : 2^p = 2 * 2^(p-1) := by
    have : p = (p-1)+1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    omega
  have tp := two_pos (p-1)
  have aux : ∀ {x y : Bin}, x.e ≤ y.e → V K x n → V K y n → x.m = y.m * 2^(y.e - x.e).toNat := by
    intro x y hle hx hy
    let B := (x.e + K).natAbs + (y.e + K).natAbs
    have a := hx (B + (x.e + K)).toNat B (by omega)
    have b := hy ((y.e - x.e).toNat + (B + (x.e + K)).toNat) B (by omega)
    rw [← a, ipow_add, ← Int.mul_assoc] at b
    exact (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (itwo_pos _)) b).symm
  have aux2 : ∀ {x y : Bin}, x.e ≤ y.e → Canon p x → Canon p y → V K x n → V K y n → x = y := by
    intro x y hle cx cy hx hy
    have h := aux hle hx hy
    have hn := congrArg Int.natAbs h
    rw [Int.natAbs_mul, ← icast_pow, Int.natAbs_ofNat] at hn
    have t2 := two_pos (y.e - x.e).toNat
    rcases cx with rfl | cx <;> rcases cy with rfl | cy
    · rfl
    · exfalso
      have h0 : y.m.natAbs * 2^(y.e - (0:Int)).toNat = 0 := hn.symm
      rcases Nat.mul_eq_zero.1 h0 with h1 | h1
      · omega
      · have := two_pos (y.e - (0:Int)).toNat; omega
    · exfalso
      simp at hn
      omega
    · have : (y.e - x.e).toNat = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro hpos
        have : 2^(y.e - x.e).toNat = 2 * 2^((y.e - x.e).toNat - 1) := by
          have h' : (y.e - x.e).toNat = ((y.e - x.e).toNat - 1) + 1 := by omega
          conv => lhs; rw [h', Nat.pow_succ]
          omega
        have t3 := two_pos ((y.e - x.e).toNat - 1)
        have : 2^(p-1) * 2 ≤ y.m.natAbs * 2^(y.e - x.e).toNat := Nat.mul_le_mul cy.1 (by omega)
        omega
      rw [this] at h
      cases x; cases y
      simp at *
      omega
  rcases Int.le_total x.e y.e with h | h
  · exact aux2 h cx cy hx hy
  · exact (aux2 h cy cx hy hx).symm

/-! Rounded operations on scaled integers. -/
def uz (p : Nat) (c : Bool) (n z : Int) : Int :=
  if c then rz p (n + z) else rz p (n + rz p z)

theorem V_num (p : Nat) (hp : 1 ≤ p) (m : Int) : V 0 (num p m) (rz p m) :=
  rn_V p hp m 1 (by decide) 0 0 m 0 0 (by omega) (by simp)

theorem V_neg {K : Int} {x : Bin} {n : Int} (h : V K x n) : V K (neg x) (-n) := by
  intro A B e
  have := h A B e
  simp only [neg, Int.neg_mul, this]

theorem V_add {p : Nat} (hp : 1 ≤ p) {K : Int} {x y : Bin} {a b : Int} (hx : V K x a) (hy : V K y b) :
    V K (add p x y) (rz p (a+b)) := by
  unfold add
  simp only
  generalize he : min x.e y.e = e
  have h1 : e ≤ x.e := by omega
  have h2 : e ≤ y.e := by omega
  let B := (e + K).natAbs
  have hA : ((B + (e+K)).toNat : Int) = B + (e+K) := by omega
  refine rn_V p hp _ 1 (by decide) e K (a+b) _ B hA ?_
  generalize (B + (e+K)).toNat = A at *
  have e1 := hx ((x.e-e).toNat + A) B (by omega)
  have e2 := hy ((y.e-e).toNat + A) B (by omega)
  rw [ipow_add, ← Int.mul_assoc] at e1 e2
  rw [Int.add_mul, e1, e2, ← Int.add_mul]; simp

theorem V_prod {K L : Int} {x y : Bin} {a b : Int} (hx : V K x a) (hy : V L y b) :
    V (K+L) ⟨x.m*y.m, x.e+y.e⟩ (a*b) := by
  let B1 := (x.e + K).natAbs
  let B2 := (y.e + L).natAbs
  have e1 := hx (B1 + (x.e+K)).toNat B1 (by omega)
  have e2 := hy (B2 + (y.e+L)).toNat B2 (by omega)
  refine V.mk ((B1 + (x.e+K)).toNat + (B2 + (y.e+L)).toNat) (B1+B2) (by simp only; omega) ?_
  generalize (B1 + (x.e+K)).toNat = A1 at *
  generalize (B2 + (y.e+L)).toNat = A2 at *
  calc x.m*y.m*2^(A1+A2) = (x.m*2^A1)*(y.m*2^A2) := by rw [ipow_add]; ac_rfl
    _ = a*b*2^(B1+B2) := by rw [e1, e2, ipow_add]; ac_rfl

theorem V_round {p : Nat} (hp : 1 ≤ p) {K : Int} {m e a : Int} (h : V K ⟨m,e⟩ a) :
    V K (rn p m 1 e) (rz p a) := by
  have hA : (((e + K).natAbs + (e+K)).toNat : Int) = ((e+K).natAbs : Int) + (e+K) := by omega
  have h1 := h _ _ hA
  exact rn_V p hp m 1 (by decide) e K a _ _ hA (by rw [Int.natCast_one, Int.mul_one]; exact h1)

theorem V_mul {p : Nat} (hp : 1 ≤ p) {K L : Int} {x y : Bin} {a b : Int} (hx : V K x a) (hy : V L y b) :
    V (K+L) (mul p x y) (rz p (a*b)) := by
  have h := V_prod hx hy
  show V (K+L) (rn p (x.m*y.m) 1 (x.e+y.e)) (rz p (a*b))
  generalize x.m*y.m = m at *
  generalize x.e+y.e = e at *
  generalize a*b = n at *
  exact V_round hp h

theorem fma_eq (p : Nat) (s x y : Bin) : fma p s x y = add p s ⟨x.m*y.m, x.e+y.e⟩ := rfl

theorem V_upd {p : Nat} (hp : 1 ≤ p) (c : Bool) {K L M : Int} {s x y : Bin} {n a b : Int}
    (hs : V M s n) (hx : V K x a) (hy : V L y b) (hM : M = K + L) :
    V M (upd p c s x y) (uz p c n (a*b)) := by
  subst hM
  unfold upd uz
  rw [fma_eq]
  cases c <;> simp only [if_true, if_false, Bool.false_eq_true]
  · exact V_add hp hs (V_mul hp hx hy)
  · exact V_add hp hs (V_prod hx hy)

theorem V_sign {K : Int} {x : Bin} {a : Int} (h : V K x a) (ha : 0 < a) : 0 < x.m := by
  have e := h ((x.e+K).natAbs + (x.e+K)).toNat (x.e+K).natAbs (by omega)
  have := Int.mul_pos ha (itwo_pos (x.e+K).natAbs)
  rw [← e] at this
  apply Int.lt_of_not_ge; intro g
  have := Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt (itwo_pos ((x.e+K).natAbs + (x.e+K)).toNat))
  omega

theorem V_sign_neg {K : Int} {x : Bin} {a : Int} (h : V K x a) (ha : a < 0) : x.m < 0 := by
  have := V_sign (V_neg h) (by omega)
  simp only [neg] at this
  omega

theorem V_div {p : Nat} (hp : 1 ≤ p) {K L : Int} {x y : Bin} {a b c : Int}
    (hx : V K x a) (hy : V L y b) (hb : 0 < b) (h : a = c * b) :
    V (K-L) (div p x y) (rz p c) := by
  have hy0 := V_sign hy hb
  unfold div
  rw [if_neg (by omega)]
  let B1 := (x.e + K).natAbs
  let B2 := (y.e + L).natAbs
  have e1 := hx (B1 + (x.e+K)).toNat B1 (by omega)
  have e2 := hy (B2 + (y.e+L)).toNat B2 (by omega)
  refine rn_V p hp x.m y.m.natAbs (by omega) (x.e-y.e) (K-L) c
    ((B1 + (x.e+K)).toNat + B2) (B1 + (B2 + (y.e+L)).toNat) (by omega) ?_
  generalize (B1 + (x.e+K)).toNat = A1 at *
  generalize (B2 + (y.e+L)).toNat = A2 at *
  have : (y.m.natAbs : Int) = y.m := by omega
  rw [this]
  calc x.m*2^(A1+B2) = (x.m*2^A1)*2^B2 := by rw [ipow_add]; ac_rfl
    _ = c*(b*2^B2)*2^B1 := by rw [e1, h]; ac_rfl
    _ = c*y.m*2^(B1+A2) := by rw [← e2, ipow_add]; ac_rfl

/-- Relative error of a rounded positive quotient, upper half. -/
theorem rn_upper (p : Nat) (hp : 1 ≤ p) (n : Int) (d : Nat) (e : Int) (hn : 0 < n) (hd : 0 < d) :
    0 < (rn p n d e).m ∧ ∀ A B : Nat, (A:Int) = B + ((rn p n d e).e - e) →
      (rn p n d e).m * 2^A * d * 2^p ≤ n * 2^B * (2^p + 1) := by
  have nn := normal p n.natAbs d hp (by omega) hd _ rfl
  have pp : 2^p = 2 * 2^(p-1) := by
    have : p = (p-1)+1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    omega
  have tp := two_pos (p-1)
  unfold rn
  rw [if_neg (show ¬(n = 0 ∨ d = 0) by omega)]
  simp only
  generalize hh0 : binade n.natAbs d + 1 - (p:Int) = h0 at *
  have w2 := le_rhe _ _ (2^(p-1)) nn.1 nn.2.1
  have sp := (rhe_spec (n.natAbs * up (-h0)) (d * up h0) nn.1).1
  generalize hu : n.natAbs * up (-h0) = u at *
  generalize hv : d * up h0 = v at *
  have key : rhe u v * v * 2^p ≤ u * (2^p + 1) := by
    have h1 : 2 * (rhe u v * v) * 2^(p-1) ≤ (2*u + v) * 2^(p-1) := Nat.mul_le_mul_right _ sp
    have h2 : (2*u+v) * 2^(p-1) = u * 2^p + 2^(p-1) * v := by
      rw [pp, Nat.add_mul]; congr 1 <;> ac_rfl
    have h3 : 2 * (rhe u v * v) * 2^(p-1) = rhe u v * v * 2^p := by rw [pp]; ac_rfl
    rw [Nat.mul_add]; omega
  have core : ∀ A B : Nat, (A:Int) = B + h0 → rhe u v * 2^A * d * 2^p ≤ n.natAbs * 2^B * (2^p+1) := by
    intro A B h
    obtain ⟨c, hc, e1, e2⟩ := up_split h0 A B h
    have := Nat.mul_le_mul_right c key
    calc rhe u v * 2^A * d * 2^p = rhe u v * v * 2^p * c := by rw [e1, ← hv]; ac_rfl
      _ ≤ _ := this
      _ = _ := by rw [e2, ← hu]; ac_rfl
  generalize rhe u v = w at *
  have hnn : ¬ n < 0 := by omega
  have cast : ∀ (w A B : Nat), w * 2^A * d * 2^p ≤ n.natAbs * 2^B * (2^p+1) →
      (w:Int) * 2^A * d * 2^p ≤ n * 2^B * (2^p + 1) := by
    intro w A B h
    have h := Int.ofNat_le.2 h
    simp only [Int.natCast_mul, Int.natCast_add, icast_pow] at h
    have : (n.natAbs : Int) = n := by omega
    rw [this] at h
    exact h
  simp only [if_neg hnn]
  constructor
  · split <;> omega
  · intro A B h
    apply cast
    split
    · rename_i hw
      rw [if_pos hw] at h
      -- A + ... : the renormalised pair has the same value
      cases A with
      | zero =>
        have := core 0 (B+1) (by omega)
        have g1 : w * 2^0 * d * 2^p = 2 * (2^(p-1) * 2^0 * d * 2^p) := by
          generalize 2^p = T at *
          rw [hw, pp]; ac_rfl
        have g2 : n.natAbs * 2^(B+1) * (2^p+1) = 2 * (n.natAbs * 2^B * (2^p+1)) := by
          rw [Nat.pow_succ]; ac_rfl
        omega
      | succ A =>
        have := core A B (by omega)
        have g : 2^(p-1) * 2^(A+1) = w * 2^A := by
          rw [hw, Nat.pow_succ]; conv => rhs; rw [pp]
          ac_rfl
        rw [g]; exact this
    · rename_i hw
      rw [if_neg hw] at h
      exact core A B (by omega)

theorem V_div_upper {p : Nat} (hp : 1 ≤ p) {K L : Int} {x y : Bin} {a b : Int}
    (hx : V K x a) (hy : V L y b) (ha : 0 < a) (hb : 0 < b) :
    ∃ (J : Nat) (c : Int), 0 < c ∧ V (K-L+J) (div p x y) c ∧
      c * b * 2^p ≤ a * 2^J * (2^p + 1) := by
  have hx0 := V_sign hx ha
  have hy0 := V_sign hy hb
  unfold div
  rw [if_neg (by omega)]
  obtain ⟨zp, up⟩ := rn_upper p hp x.m y.m.natAbs (x.e-y.e) hx0 (by omega)
  have ym : (y.m.natAbs : Int) = y.m := by omega
  rw [ym] at up
  generalize rn p x.m y.m.natAbs (x.e-y.e) = z at *
  obtain ⟨J, hJ⟩ : ∃ J : Nat, J = (z.e + K - L).natAbs := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Nat, (G:Int) = z.e + K - L + J := ⟨(z.e + K - L + J).toNat, by omega⟩
  refine ⟨J, z.m * 2^G, Int.mul_pos zp (itwo_pos _), V.mk G 0 (by omega) (by simp), ?_⟩
  obtain ⟨B1, hB1⟩ : ∃ B : Nat, B = (x.e + K).natAbs := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A : Nat, (A:Int) = B1 + (x.e+K) := ⟨(B1 + (x.e+K)).toNat, by omega⟩
  obtain ⟨B2, hB2⟩ : ∃ B : Nat, B = (y.e + L).natAbs := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : Nat, (A:Int) = B2 + (y.e+L) := ⟨(B2 + (y.e+L)).toNat, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : Nat, B = J + (z.e - (x.e-y.e)).natAbs := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Nat, (A:Int) = B + (z.e - (x.e-y.e)) := ⟨(B + (z.e-(x.e-y.e))).toNat, by omega⟩
  have e1 := hx A1 B1 hA1
  have e2 := hy A2 B2 hA2
  have u := up A B hA
  obtain ⟨s, hs⟩ : ∃ s : Nat, B1 + B + A2 = J + s := ⟨B1 + B + A2 - J, by omega⟩
  have hs2 : A + A1 + B2 = G + s := by omega
  have u := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt (itwo_pos (A1 + A2)))
  have l : z.m * 2^A * y.m * 2^p * 2^(A1+A2) = z.m * 2^G * b * 2^p * 2^s := by
    calc _ = z.m * 2^A * (y.m * 2^A2) * 2^p * 2^A1 := by rw [ipow_add]; ac_rfl
      _ = z.m * b * 2^p * 2^(A + A1 + B2) := by rw [e2, ipow_add, ipow_add]; ac_rfl
      _ = _ := by rw [hs2, ipow_add]; ac_rfl
  have r : x.m * 2^B * (2^p+1) * 2^(A1+A2) = a * 2^J * (2^p+1) * 2^s := by
    calc _ = (x.m * 2^A1) * 2^B * (2^p+1) * 2^A2 := by rw [ipow_add]; ac_rfl
      _ = a * (2^p+1) * 2^(B1 + B + A2) := by rw [e1, ipow_add, ipow_add]; ac_rfl
      _ = _ := by rw [hs, ipow_add]; ac_rfl
  rw [l, r] at u
  exact Int.le_of_mul_le_mul_right u (itwo_pos s)

theorem pow_pred {p : Nat} (hp : 1 ≤ p) : 2^p = 2 * 2^(p-1) := by
  have : p = (p-1)+1 := by omega
  conv => lhs; rw [this, Nat.pow_succ]
  omega

theorem rzn_det (p : Nat) (hp : 1 ≤ p) (a m j : Nat) (h1 : 2^(p-1) * 2^j ≤ a) (h2 : a ≤ 2^p * 2^j)
    (h3 : 2 * (m * 2^j) < 2 * a + 2^j) (h4 : 2 * a < 2 * (m * 2^j) + 2^j) : rzn p a = m * 2^j := by
  have pp := pow_pred hp
  unfold rzn
  split
  · rename_i h
    have : j = 0 := by
      rw [← Nat.pow_add] at h1
      have := pow_lt_cancel (Nat.lt_of_le_of_lt h1 h)
      omega
    subst this
    simp at *; omega
  · rename_i h
    by_cases h5 : a = 2^p * 2^j
    · have : lg a = p + j := lg_unique _ _ (by rw [h5, Nat.pow_add]; exact Nat.le_refl _)
        (by rw [h5, Nat.pow_succ, Nat.pow_add]; have := Nat.mul_pos (two_pos p) (two_pos j); omega)
      have e : lg a + 1 - p = j + 1 := by omega
      have m0 : m = 2^p := by
        have s : rhe a (2^j) = m := rhe_unique _ _ _ (two_pos j) h3 h4
        rw [h5, rhe_exact _ _ (two_pos j)] at s
        exact s.symm
      have e2 : a = 2^(p-1) * 2^(j+1) := by rw [h5, pp, Nat.pow_succ]; ac_rfl
      rw [e, m0]
      conv => lhs; rw [e2]
      rw [rhe_exact _ _ (two_pos _), ← e2, h5]
    · have : lg a = p + j - 1 := lg_unique _ _
        (by have : p + j - 1 = p - 1 + j := by omega
            rw [this, Nat.pow_add]; exact h1)
        (by have : p + j - 1 + 1 = p + j := by omega
            rw [this, Nat.pow_add]; omega)
      have e : lg a + 1 - p = j := by omega
      rw [e, rhe_unique _ _ m (two_pos j) h3 h4]

theorem rzn_rep (p : Nat) (hp : 1 ≤ p) (m j : Nat) (h : m ≤ 2^p) : rzn p (m * 2^j) = m * 2^j := by
  unfold rzn
  split
  · rfl
  · rename_i h1
    have ha : 0 < m * 2^j := by have := two_pos p; omega
    have s := lg_spec _ ha
    by_cases hj : lg (m*2^j) + 1 - p ≤ j
    · generalize lg (m*2^j) + 1 - p = H at *
      have : m * 2^j = m * 2^(j-H) * 2^H := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      rw [this, rhe_exact _ _ (two_pos H)]
    · have h2 : 2^(p+j) ≤ m * 2^j :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) s.1
      have h3 : m = 2^p := by
        rw [Nat.pow_add] at h2
        have := Nat.le_of_mul_le_mul_right h2 (two_pos j)
        omega
      have h4 : lg (m*2^j) = p + j := lg_unique _ _ h2 (by
        rw [h3, ← Nat.pow_add, Nat.pow_succ]; have := two_pos (p+j); omega)
      have e : lg (m*2^j) + 1 - p = j + 1 := by omega
      have e2 : m * 2^j = 2^(p-1) * 2^(j+1) := by rw [h3, pow_pred hp, Nat.pow_succ]; ac_rfl
      rw [e]
      conv => lhs; rw [e2]
      rw [rhe_exact _ _ (two_pos _), ← e2]

theorem rzn_err (p : Nat) (hp : 1 ≤ p) (a : Nat) :
    rzn p a * 2^p ≤ a * 2^p + a ∧ a * 2^p ≤ rzn p a * 2^p + a := by
  unfold rzn
  split
  · omega
  · rename_i h
    have s := lg_spec a (by have := two_pos p; omega)
    have hl : p ≤ lg a := by
      have := pow_lt_cancel (Nat.lt_of_le_of_lt (Nat.le_of_not_lt h) s.2)
      omega
    have e : 2^(lg a) * 2 = 2^(lg a + 1 - p) * 2^p := by
      rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega
    generalize lg a + 1 - p = H at *
    have r := rhe_spec a (2^H) (two_pos H)
    generalize rhe a (2^H) * 2^H = w at *
    have r1 := Nat.mul_le_mul_right (2^p) r.1
    have r2 := Nat.mul_le_mul_right (2^p) r.2.1
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at r1 r2
    omega

theorem rz_neg (p : Nat) (c : Int) : rz p (-c) = - rz p c := by
  unfold rz
  rw [Int.natAbs_neg]
  by_cases h : c = 0
  · subst h; simp [rzn, two_pos]
  · split <;> split <;> omega

theorem rz_nat (p : Nat) (a : Nat) : rz p a = rzn p a := by
  unfold rz; rw [if_neg (by omega)]; rfl

/-- Powers of two as integers. -/
def P2 (W : Int) : Prop := ∃ j : Nat, W = 2^j

theorem P2.mul {a b : Int} : P2 a → P2 b → P2 (a*b)
  | ⟨i, hi⟩, ⟨j, hj⟩ => ⟨i+j, by rw [hi, hj, ipow_add]⟩
theorem P2.pos {a : Int} : P2 a → 0 < a
  | ⟨i, hi⟩ => by rw [hi]; exact itwo_pos i

section
variable {p : Nat} (hp : 1 ≤ p) {t : Int} (ht : t = 2^p)
include hp ht

/-- m * W is a p-bit number. -/
theorem rz_rep {n : Int} (m W : Int) (hW : P2 W) (e : n = m * W) (h1 : -t ≤ m) (h2 : m ≤ t) :
    rz p n = n := by
  obtain ⟨j, hj⟩ := hW
  have pos : ∀ a : Nat, a ≤ 2^p → rz p ((a:Int) * W) = a * W := by
    intro a ha
    have := rzn_rep p hp a j ha
    have c : (a:Int) * W = ((a * 2^j : Nat) : Int) := by rw [hj, Int.natCast_mul, icast_pow]
    rw [c, rz_nat, this]
  have tc : t = ((2^p : Nat) : Int) := by rw [ht, icast_pow]
  subst e
  by_cases hm : 0 ≤ m
  · have := pos m.toNat (by omega)
    rwa [Int.toNat_of_nonneg hm] at this
  · have := pos (-m).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega), Int.neg_mul, rz_neg] at this
    omega

/-- The rounded value is m * W, if n lies in the closed binade of spacing W and is closer
    than W/2 to m * W. -/
theorem rz_det {n : Int} (m W : Int) (hW : P2 W) (h1 : t * W ≤ 2 * n) (h2 : n ≤ t * W)
    (h3 : 2 * (m * W) < 2 * n + W) (h4 : 2 * n < 2 * (m * W) + W) : rz p n = m * W := by
  have W0 := hW.pos
  obtain ⟨j, hj⟩ := hW
  have tc : t = ((2^p : Nat) : Int) := by rw [ht, icast_pow]
  have t0 : 0 < t := by rw [ht]; exact itwo_pos p
  have n0 : 0 < n := by have := Int.mul_pos t0 W0; omega
  have wc : W = ((2^j : Nat) : Int) := by rw [hj, icast_pow]
  have m0 : 0 ≤ m := by
    apply Int.le_of_not_gt; intro g
    have := Int.mul_le_mul_of_nonneg_right (show m ≤ -1 by omega) (Int.le_of_lt W0)
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) (Int.le_of_lt W0)
    omega
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt n0)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le m0
  have c1 : t * W = ((2^p * 2^j : Nat) : Int) := by rw [tc, wc, Int.natCast_mul]
  have c2 : (m:Int) * W = ((m * 2^j : Nat) : Int) := by rw [wc, Int.natCast_mul]
  have c3 : 2^p * 2^j = 2 * (2^(p-1) * 2^j) := by rw [pow_pred hp]; ac_rfl
  rw [c1] at h1 h2
  rw [c2] at h3 h4
  rw [c2, rz_nat, rzn_det p hp a m j (by omega) (by omega) (by omega) (by omega)]

theorem rz_err (n : Int) (h : 0 ≤ n) : rz p n * t ≤ n * t + n ∧ n * t ≤ rz p n * t + n := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
  have tc : t = ((2^p : Nat) : Int) := by rw [ht, icast_pow]
  have := rzn_err p hp a
  rw [rz_nat, tc, ← Int.natCast_mul, ← Int.natCast_mul]
  omega

theorem rz_nonneg (n : Int) (h : 0 ≤ n) : 0 ≤ rz p n := by
  unfold rz; rw [if_neg (by omega)]; omega

theorem rz_idem (n : Int) : rz p (rz p n) = rz p n := by
  have tc : t = ((2^p : Nat) : Int) := by rw [ht, icast_pow]
  have key : ∀ a : Nat, rz p (rzn p a) = rzn p a := by
    intro a
    by_cases h : a < 2^p
    · have : rzn p a = a := by unfold rzn; rw [if_pos h]
      rw [this, rz_nat, this]
    · have e : rzn p a = rhe a (2^(lg a + 1 - p)) * 2^(lg a + 1 - p) := by unfold rzn; rw [if_neg h]
      have s := lg_spec a (by have := two_pos p; omega)
      have hl : p ≤ lg a := by
        have := pow_lt_cancel (Nat.lt_of_le_of_lt (Nat.le_of_not_lt h) s.2)
        omega
      have := rhe_le a (2^(lg a + 1 - p)) (2^p) (two_pos _) (by
        rw [← Nat.pow_add]
        have : p + (lg a + 1 - p) = lg a + 1 := by omega
        rw [this]; omega)
      rw [e, rz_nat, rzn_rep p hp _ _ this]
  unfold rz
  by_cases h : n < 0
  · simp only [if_pos h]
    have := key n.natAbs
    have r := rz_neg p (rzn p n.natAbs)
    unfold rz at this r
    rw [r, this]
  · simp only [if_neg h]
    exact key _
end

theorem lit1 (a : Int) (n : Nat) : a * (no_index (OfNat.ofNat n : Int)) = OfNat.ofNat n * a := Int.mul_comm _ _
theorem lit2 (a b : Int) (n : Nat) : a * ((no_index (OfNat.ofNat n : Int)) * b) = OfNat.ofNat n * (a * b) :=
  Int.mul_left_comm _ _ _

open Lean.Parser.Tactic in
/-- Expand products, collect the numerals, and leave a linear problem in the monomials. -/
macro "poly" l:(location)? : tactic => `(tactic| (
  (try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.reduceMul] $(l)?);
  (try simp only [lit1, lit2, Int.reduceMul] $(l)?); all_goals omega))

/-! Lists. -/
def VL (K : Int) : Vec → List Int → Prop
  | [], [] => True
  | x::xs, n::ns => V K x n ∧ VL K xs ns
  | _, _ => False

def CL (p : Nat) : Vec → Prop
  | [] => True
  | x::xs => Canon p x ∧ CL p xs

theorem VL_ext {p : Nat} (hp : 1 ≤ p) {K : Int} : ∀ {x y : Vec} {n : List Int},
    CL p x → CL p y → VL K x n → VL K y n → x = y
  | [], [], [], _, _, _, _ => rfl
  | x::xs, y::ys, n::ns, cx, cy, hx, hy => by
    rw [canon_ext cx.1 cy.1 hx.1 hy.1 hp, VL_ext hp cx.2 cy.2 hx.2 hy.2]
  | [], _::_, [], _, _, _, h => h.elim
  | [], _, _::_, _, _, h, _ => h.elim
  | _::_, _, [], _, _, h, _ => h.elim
  | _::_, [], _::_, _, _, _, h => h.elim

def dotz (p : Nat) (c : Nat → Bool) : Nat → Int → List Int → List Int → Int
  | i, s, a::x, b::y => dotz p c (i+1) (uz p (c i) s (a*b)) x y
  | _, s, _, _ => s

theorem V_dotFrom {p : Nat} (hp : 1 ≤ p) (c : Nat → Bool) {K L : Int} : ∀ (i : Nat) {s : Bin} {n : Int}
    {x y : Vec} {a b : List Int}, V (K+L) s n → VL K x a → VL L y b →
    V (K+L) (dotFrom p c i s x y) (dotz p c i n a b)
  | i, s, n, x::xs, y::ys, a::as, b::bs, hs, hx, hy => by
    unfold dotFrom dotz
    exact V_dotFrom hp c (i+1) (V_upd hp (c i) hs hx.1 hy.1 rfl) hx.2 hy.2
  | i, s, n, [], y, [], b, hs, hx, hy => by unfold dotFrom dotz; exact hs
  | i, s, n, x::xs, [], a::as, [], hs, hx, hy => by unfold dotFrom dotz; exact hs
  | i, s, n, [], y, _::_, b, hs, hx, hy => hx.elim
  | i, s, n, _::_, y, [], b, hs, hx, hy => hx.elim
  | i, s, n, _::_, [], _::_, _::_, hs, hx, hy => hy.elim
  | i, s, n, _::_, _::_, _::_, [], hs, hx, hy => hy.elim

theorem V_dot {p : Nat} (hp : 1 ≤ p) (c : Nat → Bool) {K L M : Int} {x y : Vec} {a b : List Int}
    (hx : VL K x a) (hy : VL L y b) (hM : M = K + L) : V M (dot p c x y) (dotz p c 0 0 a b) := by
  subst hM
  exact V_dotFrom hp c 0 (V.zero _) hx hy

def VM (K : Int) : List Vec → List (List Int) → Prop
  | [], [] => True
  | x::xs, n::ns => VL K x n ∧ VM K xs ns
  | _, _ => False

def mulVecz (p : Nat) (c : Nat → Nat → Bool) : Nat → List (List Int) → List Int → List Int
  | i, row::A, h => dotz p (c i) 0 0 row h :: mulVecz p c (i+1) A h
  | _, [], _ => []

theorem V_mulVec {p : Nat} (hp : 1 ≤ p) (c : Nat → Nat → Bool) {K L M : Int} {h : Vec} {b : List Int}
    (hh : VL L h b) (hM : M = K + L) : ∀ (i : Nat) {A : List Vec} {a : List (List Int)}, VM K A a →
    VL M (mulVec p c i A h) (mulVecz p c i a b)
  | i, [], [], _ => by unfold mulVec mulVecz; trivial
  | i, r::A, s::a, hA => by
    unfold mulVec mulVecz
    exact ⟨V_dot hp (c i) hA.1 hh hM, V_mulVec hp c hh hM (i+1) hA.2⟩
  | i, [], _::_, h => h.elim
  | i, _::_, [], h => h.elim

def axpyz (p : Nat) (c : Nat → Bool) : Nat → List Int → Int → List Int → List Int
  | i, u::x, a, v::y => uz p (c i) u (a*v) :: axpyz p c (i+1) x a y
  | _, _, _, _ => []

theorem V_axpy {p : Nat} (hp : 1 ≤ p) (c : Nat → Bool) {K L M : Int} {α : Bin} {a : Int} (ha : V K α a)
    (hM : M = K + L) : ∀ (i : Nat) {x y : Vec} {m n : List Int}, VL M x m → VL L y n →
    VL M (axpy p c i x α y) (axpyz p c i m a n)
  | i, x::xs, y::ys, m::ms, n::ns, hx, hy => by
    unfold axpy axpyz
    exact ⟨V_upd hp (c i) hx.1 ha hy.1 hM, V_axpy hp c ha hM (i+1) hx.2 hy.2⟩
  | i, [], y, [], n, hx, hy => by unfold axpy axpyz; trivial
  | i, x::xs, [], a::as, [], hx, hy => by unfold axpy axpyz; trivial
  | i, [], y, _::_, b, hx, hy => hx.elim
  | i, _::_, y, [], b, hx, hy => hx.elim
  | i, _::_, [], _::_, _::_, hx, hy => hy.elim
  | i, _::_, _::_, _::_, [], hx, hy => hy.elim

theorem upd_canon {p : Nat} (hp : 1 ≤ p) (c : Bool) (s a b : Bin) : Canon p (upd p c s a b) := by
  unfold upd
  split
  · exact rn_canon p hp _ _ _
  · exact rn_canon p hp _ _ _

theorem axpy_canon {p : Nat} (hp : 1 ≤ p) (c : Nat → Bool) (α : Bin) : ∀ (i : Nat) (x y : Vec),
    CL p (axpy p c i x α y)
  | i, x::xs, y::ys => by unfold axpy; exact ⟨upd_canon hp _ _ _ _, axpy_canon hp c α (i+1) xs ys⟩
  | i, [], y => by unfold axpy; trivial
  | i, _::_, [] => by unfold axpy; trivial

theorem dotFrom_canon {p : Nat} (hp : 1 ≤ p) (c : Nat → Bool) : ∀ (i : Nat) (s : Bin) (x y : Vec),
    Canon p s → Canon p (dotFrom p c i s x y)
  | i, s, x::xs, y::ys, _ => by unfold dotFrom; exact dotFrom_canon hp c (i+1) _ xs ys (upd_canon hp _ _ _ _)
  | i, s, [], y, h => by unfold dotFrom; exact h
  | i, s, _::_, [], h => by unfold dotFrom; exact h

theorem V.cast {K L : Int} {x : Bin} {m n : Int} (h : V K x m) (e : K = L) (f : m = n) : V L x n := by
  subst e f; exact h

theorem V.unscale {K : Int} {x : Bin} {n : Int} (j : Nat) (h : V (K+j) x (n * 2^j)) : V K x n := by
  let B := (x.e + K).natAbs
  have e := h (B + j + (x.e + K)).toNat B (by omega)
  refine V.mk (B + j + (x.e + K)).toNat (B + j) (by omega) ?_
  rw [e, ipow_add]; ac_rfl

/-! The two steps, for general p ≥ 7. Here t = 2^p = 128 s. -/
section
variable {p : Nat} (hp : 1 ≤ p) {t s : Int} (ht : t = 2^p) (hs : t = 128 * s) (s1 : 1 ≤ s)
include hp ht

theorem uz_exact (c : Bool) {n z r : Int} (h1 : rz p z = z) (h2 : rz p (n + z) = r) : uz p c n z = r := by
  unfold uz; rw [h1]; split <;> exact h2

theorem uz_zero (c : Bool) {n : Int} (h : rz p n = n) : uz p c n 0 = n :=
  uz_exact hp ht c (by simp [rz, rzn, two_pos]) (by simpa using h)

theorem uz_first (c : Bool) (z : Int) : uz p c 0 z = rz p z := by
  unfold uz
  rw [Int.zero_add, Int.zero_add, rz_idem hp ht]
  split <;> rfl

include hs s1
theorem rz_rel (n : Int) (h : 0 ≤ n) : 128 * rz p n ≤ 129 * n ∧ 127 * n ≤ 128 * rz p n := by
  have e := rz_err hp ht n h
  generalize rz p n = r at *
  constructor
  · apply Int.le_of_not_gt; intro g
    have := Int.mul_le_mul_of_nonneg_left (show 128 ≤ t by omega) (show 0 ≤ r - n by omega)
    rw [Int.sub_mul, Int.sub_mul] at this
    omega
  · apply Int.le_of_not_gt; intro g
    have := Int.mul_le_mul_of_nonneg_left (show 128 ≤ t by omega) (show 0 ≤ n - r by omega)
    rw [Int.sub_mul, Int.sub_mul] at this
    omega

/-- An update s + z with s = m W > 0 and 0 ≤ z well below W/2 returns s. -/
theorem uz_absorb (c : Bool) {n z : Int} (m W : Int) (hW : P2 W) (e : n = m * W) (h1 : t ≤ 2 * m)
    (h2 : m + 1 ≤ t) (z0 : 0 ≤ z) (z1 : 129 * z < 64 * W) : uz p c n z = n := by
  have W0 := hW.pos
  have key : ∀ y, 0 ≤ y → 2 * y < W → rz p (n + y) = n := by
    intro y y0 y1
    have a := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt W0)
    have b := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt W0)
    rw [Int.mul_assoc] at a
    rw [Int.add_mul, Int.one_mul] at b
    rw [e]
    exact rz_det hp ht m W hW (by omega) (by omega) (by omega) (by omega)
  have r := rz_rel hp ht hs s1 z z0
  have r0 := rz_nonneg hp ht z z0
  unfold uz
  split
  · exact key z z0 (by omega)
  · exact key _ r0 (by omega)
end

theorem P2.lit (j : Nat) {a : Int} (h : a = 2^j) : P2 a := ⟨j, h⟩

/-- The stored matrix times 128 t². -/
def matz (S E : Int) : List (List Int) :=
  [[3*S,  -2*S, -1*S, 0,    0,    0,    0,    E],
   [-2*S, 2*S,  0,    0,    0,    0,    0,    0],
   [-1*S, 0,    2*S,  -1*S, 0,    0,    0,    -E],
   [0,    0,    -1*S, 2*S,  -1*S, 0,    0,    2],
   [0,    0,    0,    -1*S, 2*S,  -1*S, 0,    0],
   [0,    0,    0,    0,    -1*S, 2*S,  -1*S, 0],
   [0,    0,    0,    0,    0,    -1*S, 2*S,  -1*S],
   [E,    0,    -E,   2,    0,    0,    -1*S, 1*S]]

def rep8 (a : Int) : List Int := [a,a,a,a,a,a,a,a]

section
variable {p : Nat} (hp : 1 ≤ p) {t s : Int} (ht : t = 2^p) (hs : t = 128 * s) (s1 : 1 ≤ s)
include hp ht hs s1

omit hp hs s1 in
theorem S_pow : (2:Int)^(2*p+7) = 128*(t*t) := by
  have : 2*p+7 = 7+(p+p) := by omega
  rw [this, ipow_add, ipow_add, ← ht]; rfl

theorem rz_small (m : Int) (h : -128 ≤ m ∧ m ≤ 128) : rz p m = m :=
  rz_rep hp ht m 1 ⟨0, rfl⟩ (by omega) (by omega) (by omega)

theorem E_rep : rz p (5*t+16) = 5*t+16 :=
  rz_rep hp ht (80*s+2) 8 (P2.lit 3 rfl) (by omega) (by omega) (by omega)

theorem num_scaled (m : Int) (h : -128 ≤ m ∧ m ≤ 128) :
    V ((2*p+7 : Nat) : Int) (num p m) (m * (128*(t*t))) := by
  have := (V_num p hp m).scale (2*p+7)
  rw [S_pow ht, rz_small hp ht hs s1 m h] at this
  exact this.cast (by omega) rfl

/-- Every stored entry is the exact entry. -/
theorem V_matrix : VM ((2*p+7 : Nat) : Int) (matrix p) (matz (128*(t*t)) (5*t+16)) := by
  have n := num_scaled hp ht hs s1
  have z : V ((2*p+7 : Nat) : Int) (num p 0) 0 := (n 0 (by omega)).cast rfl (by omega)
  have T : ((2^p : Nat) : Int) = t := by rw [ht, icast_pow]
  have tpos := two_pos p
  have dpos := Nat.mul_pos tpos tpos
  have e : V ((2*p+7 : Nat) : Int) (rn p ((5*2^p+16 : Nat) : Int) (128*(2^p*2^p)) 0) (5*t+16) := by
    have := rn_V p hp ((5*2^p+16 : Nat) : Int) (128*(2^p*2^p)) (by omega) 0 ((2*p+7 : Nat) : Int) (5*t+16)
      (2*p+7) 0 (by omega) (by
        rw [S_pow ht]; simp only [Int.natCast_add, Int.natCast_mul, T]; simp)
    rwa [E_rep hp ht hs s1] at this
  have d : V ((2*p+7 : Nat) : Int) (rn p 1 (64*(2^p*2^p)) 0) 2 := by
    have := rn_V p hp 1 (64*(2^p*2^p)) (by omega) 0 ((2*p+7 : Nat) : Int) 2
      (2*p+7) 0 (by omega) (by
        rw [S_pow ht]; simp only [Int.natCast_mul, T]; simp; omega)
    rwa [rz_small hp ht hs s1 2 (by omega)] at this
  have a3 := n 3 (by omega)
  have a2 := n 2 (by omega)
  have a1 := n 1 (by omega)
  have b1 := n (-1) (by omega)
  have b2 := n (-2) (by omega)
  have ne := V_neg e
  exact ⟨⟨a3,b2,b1,z,z,z,z,e,trivial⟩, ⟨b2,a2,z,z,z,z,z,z,trivial⟩, ⟨b1,z,a2,b1,z,z,z,ne,trivial⟩,
    ⟨z,z,b1,a2,b1,z,z,d,trivial⟩, ⟨z,z,z,b1,a2,b1,z,z,trivial⟩, ⟨z,z,z,z,b1,a2,b1,z,trivial⟩,
    ⟨z,z,z,z,z,b1,a2,b1,trivial⟩, ⟨e,z,ne,d,z,z,b1,a1,trivial⟩, trivial⟩

/-- Rows 2 to 7 for a constant direction H. -/
theorem rows (c : Nat → Nat → Bool) {S E H : Int} (r1 : rz p (S*H) = S*H) (r2 : rz p (2*(S*H)) = 2*(S*H))
    (rH : rz p (2*H) = 2*H) :
    mulVecz p c 0 (matz S E) (rep8 H) =
      [dotz p (c 0) 0 0 [3*S, -2*S, -1*S, 0, 0, 0, 0, E] (rep8 H), 0, -(rz p (E*H)), 2*H, 0, 0, 0,
       dotz p (c 7) 0 0 [E, 0, -E, 2, 0, 0, -1*S, 1*S] (rep8 H)] := by
  have z0 : rz p 0 = 0 := by simp [rz, rzn, two_pos]
  have m1 : rz p (-(S*H)) = -(S*H) := by rw [rz_neg, r1]
  have m2 : rz p (-(2*(S*H))) = -(2*(S*H)) := by rw [rz_neg, r2]
  have f := uz_first hp ht
  have zz := fun (c : Bool) (n : Int) (h : rz p n = n) => uz_zero hp ht c h
  have zE : ∀ c, uz p c (-(rz p (E*H))) 0 = -(rz p (E*H)) :=
    fun c => uz_zero hp ht c (by rw [rz_neg, rz_idem hp ht])
  have a1 : ∀ c, uz p c (-(2*(S*H))) (2*(S*H)) = 0 := fun c => uz_exact hp ht c r2 (by rw [Int.add_left_neg, z0])
  have a2 : ∀ c, uz p c (-(S*H)) (2*(S*H)) = S*H := fun c => uz_exact hp ht c r2 (by
    have : -(S*H) + 2*(S*H) = S*H := by omega
    rw [this, r1])
  have a3 : ∀ c, uz p c (S*H) (-(S*H)) = 0 := fun c => uz_exact hp ht c m1 (by rw [Int.add_right_neg, z0])
  simp only [matz, mulVecz, rep8]
  simp only [dotz, Int.mul_assoc, Int.neg_mul, Int.zero_mul, Int.one_mul, f, z0, m1, m2, r1, r2, rH, zz, a1, a2, a3,
    rz_neg, zE]

/-- The norm of the residual of the fixed state. -/
theorem norm_fixed (c : Nat → Bool) {R P : Int} (hR : R = 20*t+64) (hP : P = 100*(t*t)+640*t) :
    dotz p c 0 0 [-R,1,R,-7,1,1,1,1] [-R,1,R,-7,1,1,1,1] = 8*P := by
  have Pt : P2 t := ⟨p, ht⟩
  have tt : 128*t ≤ t*t := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have ts : t*t = 128*(t*s) := by rw [Int.mul_comm t s, ← Int.mul_assoc, ← hs]
  have W1 : P2 (512*t) := (P2.lit 9 rfl).mul Pt
  have W2 : P2 (1024*t) := (P2.lit 10 rfl).mul Pt
  have RR : R*R = 400*(t*t) + 2560*t + 4096 := by subst hR; poly
  have q1 : 4*P = (100*s+5)*(512*t) := by subst hP; poly
  have q2 : 8*P = (100*s+5)*(1024*t) := by subst hP; poly
  have t1 : t*(512*t) = 512*(t*t) := by poly
  have t2 : t*(1024*t) = 1024*(t*t) := by poly
  have rR : rz p (R*R) = 4*P := by
    rw [q1]
    exact rz_det hp ht _ _ W1 (by omega) (by omega) (by omega) (by omega)
  have r8 : rz p (8*P) = 8*P := rz_rep hp ht _ _ W2 q2 (by omega) (by omega)
  have n1 : ∀ c, uz p c 0 (R*R) = 4*P := fun c => by rw [uz_first hp ht, rR]
  have n2 : ∀ c, uz p c (4*P) 1 = 4*P := fun c =>
    uz_absorb hp ht hs s1 c _ _ W1 q1 (by omega) (by omega) (by omega) (by omega)
  have n3 : ∀ c, uz p c (4*P) (R*R) = 8*P := fun c => by
    unfold uz; rw [rR]
    split
    · rw [q2]
      exact rz_det hp ht _ _ W2 (by omega) (by omega) (by omega) (by omega)
    · rw [← r8]; congr 1; omega
  have n4 : ∀ c, uz p c (8*P) 49 = 8*P := fun c =>
    uz_absorb hp ht hs s1 c _ _ W2 q2 (by omega) (by omega) (by omega) (by omega)
  have n5 : ∀ c, uz p c (8*P) 1 = 8*P := fun c =>
    uz_absorb hp ht hs s1 c _ _ W2 q2 (by omega) (by omega) (by omega) (by omega)
  have s7 : (-7:Int) * -7 = 49 := by decide
  simp only [dotz, Int.neg_mul_neg, s7, Int.mul_one, n1, n2, n3, n4, n5]

/-- Adding a residual entry to P gives P. -/
theorem dir_fixed (c : Bool) {r P : Int} (hP : P = 100*(t*t)+640*t) (h : -(20*t+64) ≤ r ∧ r ≤ 20*t+64) :
    uz p c r P = P := by
  have Pt : P2 t := ⟨p, ht⟩
  have tt : 128*t ≤ t*t := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have ts : t*t = 128*(t*s) := by rw [Int.mul_comm t s, ← Int.mul_assoc, ← hs]
  have W1 : P2 (128*t) := (P2.lit 7 rfl).mul Pt
  have q1 : P = (100*s+5)*(128*t) := by subst hP; poly
  have t1 : t*(128*t) = 128*(t*t) := by poly
  refine uz_exact hp ht c (rz_rep hp ht _ _ W1 q1 (by omega) (by omega)) ?_
  conv => rhs; rw [q1]
  exact rz_det hp ht _ _ W1 (by omega) (by omega) (by omega) (by omega)

/-- The end of a step: once r' has its final value, the new norm and direction follow. -/
theorem tail (cn ch : Nat → Bool) {R P H k : Int} (hR : R = 20*t+64) (hP : P = 100*(t*t)+640*t)
    (hk : P = k*H) (rk : rz p k = k) (H0 : 0 < H) {r h : Vec} {rho : Bin}
    (hr : VL 0 r [-R,1,R,-7,1,1,1,1]) (hh : VL 0 h (rep8 H)) (hrho : V 0 rho (8*H)) :
    V 0 (dot p cn r r) (8*P) ∧ VL 0 (axpy p ch 0 r (div p (dot p cn r r) rho) h) (rep8 P) := by
  have a := V_dot hp cn hr hr (M := 0) (by omega)
  rw [norm_fixed hp ht hs s1 cn hR hP] at a
  refine ⟨a, ?_⟩
  have b := V_div hp a hrho (c := k) (by omega) (by rw [hk]; exact Int.mul_left_comm _ _ _)
  rw [rk] at b
  have x := V_axpy hp ch b (M := 0) (by omega) 0 hr hh
  have d := fun c r h => dir_fixed hp ht hs s1 c (r := r) hP h
  simp only [axpyz, rep8, ← hk] at x
  rw [d _ (-R) (by omega), d _ 1 (by omega), d _ R (by omega), d _ (-7) (by omega), d _ 1 (by omega),
    d _ 1 (by omega), d _ 1 (by omega), d _ 1 (by omega)] at x
  exact x

/-- Rows one and eight for the direction b. -/
theorem first_rows (c1 c8 : Nat → Bool) {S E : Int} (hS : S = 128*(t*t)) (hE : E = 5*t+16) :
    dotz p c1 0 0 [3*S, -2*S, -1*S, 0, 0, 0, 0, E] (rep8 1) = E ∧
    dotz p c8 0 0 [E, 0, -E, 2, 0, 0, -1*S, 1*S] (rep8 1) = 0 := by
  have Pt : P2 t := ⟨p, ht⟩
  have tt : 128*t ≤ t*t := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have WS : P2 S := by rw [hS]; exact (P2.lit 7 rfl).mul (Pt.mul Pt)
  have z0 : rz p 0 = 0 := by simp [rz, rzn, two_pos]
  have f := uz_first hp ht
  have zz := fun (c : Bool) (n : Int) (h : rz p n = n) => uz_zero hp ht c h
  have mS : ∀ m : Int, -128 ≤ m → m ≤ 128 → rz p (m*S) = m*S := fun m h1 h2 =>
    rz_rep hp ht m S WS rfl (by omega) (by omega)
  have s3 := mS 3 (by omega) (by omega)
  have s2 := mS (-2) (by omega) (by omega)
  have sm := mS (-1) (by omega) (by omega)
  have sp := mS 1 (by omega) (by omega)
  have rE : rz p E = E := by rw [hE]; exact E_rep hp ht hs s1
  have r2 := rz_small hp ht hs s1 2 (by omega)
  have a1 : ∀ c, uz p c (3*S) (-2*S) = 1*S := fun c => uz_exact hp ht c s2 (by
    have : 3*S + -2*S = 1*S := by omega
    rw [this, sp])
  have a2 : ∀ c, uz p c (1*S) (-1*S) = 0 := fun c => uz_exact hp ht c sm (by
    have : 1*S + -1*S = 0 := by omega
    rw [this, z0])
  have a3 : ∀ c, uz p c E (-E) = 0 := fun c => uz_exact hp ht c (by rw [rz_neg, rE]) (by
    rw [Int.add_right_neg, z0])
  have a4 : ∀ c, uz p c 2 (-1*S) = -1*S := fun c => uz_exact hp ht c sm (by
    have W1 : P2 (t*128) := Pt.mul (P2.lit 7 rfl)
    have e : 2 + -1*S = -(S-2) := by omega
    have e2 : S = t*(t*128) := by rw [hS]; poly
    have e3 : -1*S = -(t*(t*128)) := by omega
    rw [e, rz_neg, e3]
    congr 1
    exact rz_det hp ht _ _ W1 (by omega) (by omega) (by omega) (by omega))
  have a5 : ∀ c, uz p c (-1*S) (1*S) = 0 := fun c => uz_exact hp ht c sp (by
    have : -1*S + 1*S = 0 := by omega
    rw [this, z0])
  constructor
  · simp only [dotz, rep8, Int.mul_one, Int.zero_mul, f, zz, s3, a1, a2, z0, rE]
  · simp only [dotz, rep8, Int.mul_one, Int.zero_mul, f, zz, rE, a3, a4, a5, z0, r2]
end

section
variable {p : Nat} (hp : 1 ≤ p) {t s : Int} (ht : t = 2^p) (hs : t = 128 * s) (s1 : 1 ≤ s)
include hp ht hs s1

theorem uz_neg (c : Bool) (n z : Int) : uz p c (-n) (-z) = -uz p c n z := by
  have e1 : -n + -z = -(n + z) := by omega
  have e2 : -n + -(rz p z) = -(n + rz p z) := by omega
  unfold uz
  rw [rz_neg, e1, e2, rz_neg, rz_neg]
  split <;> rfl

/-- Row one for the direction P: 3P is rounded upwards by 128 t. -/
theorem second_row1 (c : Nat → Bool) {S E P Q : Int} (hS : S = 128*(t*t)) (hE : E = 5*t+16)
    (hP : P = 100*(t*t)+640*t) (hQ : Q = t*S) :
    127*Q ≤ dotz p c 0 0 [3*S, -2*S, -1*S, 0, 0, 0, 0, E] (rep8 P) ∧
    dotz p c 0 0 [3*S, -2*S, -1*S, 0, 0, 0, 0, E] (rep8 P) ≤ 134*Q := by
  have Pt : P2 t := ⟨p, ht⟩
  have t0 : 0 ≤ t := by omega
  have tt : 128*t ≤ t*t := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have ts : t*t = 128*(t*s) := by rw [Int.mul_comm t s, ← Int.mul_assoc, ← hs]
  have WS : P2 S := by rw [hS]; exact (P2.lit 7 rfl).mul (Pt.mul Pt)
  have S0 := WS.pos
  have WQ : P2 Q := by rw [hQ]; exact Pt.mul WS
  have W1 : P2 (128*Q) := (P2.lit 7 rfl).mul WQ
  have W2 : P2 (512*Q) := (P2.lit 9 rfl).mul WQ
  have PS : P*S = (100*s+5)*(128*Q) := by
    have : P = (100*s+5)*(128*t) := by subst hP; poly
    rw [this, hQ]; ac_rfl
  -- all quantities as multiples of s*Q and Q
  have PS' : P*S = 12800*(s*Q) + 640*Q := by rw [PS]; poly
  have sQ : Q ≤ s*Q := by
    have := Int.mul_le_mul_of_nonneg_right s1 (Int.le_of_lt WQ.pos); omega
  have Q0 := WQ.pos
  have tQ : t*(512*Q) = 65536*(s*Q) := by rw [hs]; poly
  have a1 : ∀ c, uz p c 0 (3*(P*S)) = (75*s+4)*(512*Q) := fun c => by
    rw [uz_first hp ht]
    have : (75*s+4)*(512*Q) = 38400*(s*Q) + 2048*Q := by poly
    exact rz_det hp ht _ _ W2 (by omega) (by omega) (by omega) (by omega)
  have e1 : (75*s+4)*(512*Q) = 38400*(s*Q) + 2048*Q := by poly
  have e2 : (100*s+6)*(128*Q) = 12800*(s*Q) + 768*Q := by poly
  have r1 : rz p (P*S) = P*S := rz_rep hp ht _ _ W1 PS (by omega) (by omega)
  have r2 : rz p (2*(P*S)) = 2*(P*S) :=
    rz_rep hp ht (100*s+5) (2*(128*Q)) ((P2.lit 1 rfl).mul W1) (by rw [PS]; exact Int.mul_left_comm _ _ _)
      (by omega) (by omega)
  have a2 : ∀ c, uz p c ((75*s+4)*(512*Q)) (-(2*(P*S))) = (100*s+6)*(128*Q) := fun c =>
    uz_exact hp ht c (by rw [rz_neg, r2]) (by
      have : (75*s+4)*(512*Q) + -(2*(P*S)) = (100*s+6)*(128*Q) := by omega
      rw [this]; exact rz_rep hp ht _ _ W1 rfl (by omega) (by omega))
  have rQ : rz p (128*Q) = 128*Q := rz_rep hp ht 1 _ W1 (by omega) (by omega) (by omega)
  have a3 : ∀ c, uz p c ((100*s+6)*(128*Q)) (-(P*S)) = 128*Q := fun c =>
    uz_exact hp ht c (by rw [rz_neg, r1]) (by
      have : (100*s+6)*(128*Q) + -(P*S) = 128*Q := by omega
      rw [this]; exact rQ)
  have a4 : ∀ c, uz p c (128*Q) 0 = 128*Q := fun c => uz_zero hp ht c rQ
  have sw : S*P = P*S := Int.mul_comm _ _
  simp only [dotz, rep8, Int.mul_assoc, Int.neg_mul, Int.one_mul, Int.zero_mul, sw, a1, a2, a3, a4]
  -- the last term
  have EP : 0 ≤ E*P ∧ 128*(E*P) ≤ 540*Q := by
    have ttt : 128*(t*t) ≤ t*(t*t) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have e : E*P = 500*(t*(t*t)) + 4800*(t*t) + 10240*t := by subst hE hP; poly
    have q : Q = 128*(t*(t*t)) := by subst hQ hS; poly
    omega
  generalize E*P = Y at *
  have y := rz_rel hp ht hs s1 Y EP.1
  have key : ∀ z, 0 ≤ z → 128*z ≤ 545*Q → 127*Q ≤ rz p (128*Q + z) ∧ rz p (128*Q + z) ≤ 134*Q := by
    intro z z0 z1
    have := rz_rel hp ht hs s1 (128*Q+z) (by omega)
    omega
  unfold uz
  split
  · exact key Y EP.1 (by omega)
  · exact key _ (rz_nonneg hp ht Y EP.1) (by omega)

/-- Row eight for the direction P cancels, although the first two terms may leave a remainder. -/
theorem second_row8 (c : Nat → Bool) {S E P Q : Int} (hS : S = 128*(t*t)) (hE : E = 5*t+16)
    (hP : P = 100*(t*t)+640*t) (hQ : Q = t*S) :
    dotz p c 0 0 [E, 0, -E, 2, 0, 0, -1*S, 1*S] (rep8 P) = 0 := by
  have Pt : P2 t := ⟨p, ht⟩
  have t0 : 0 < t := by omega
  have tt : 128*t ≤ t*t := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have ts : t*t = 128*(t*s) := by rw [Int.mul_comm t s, ← Int.mul_assoc, ← hs]
  have WS : P2 S := by rw [hS]; exact (P2.lit 7 rfl).mul (Pt.mul Pt)
  have S0 := WS.pos
  have WQ : P2 Q := by rw [hQ]; exact Pt.mul WS
  have W1 : P2 (128*Q) := (P2.lit 7 rfl).mul WQ
  have PS : P*S = (100*s+5)*(128*Q) := by
    have : P = (100*s+5)*(128*t) := by subst hP; poly
    rw [this, hQ]; ac_rfl
  have PS' : P*S = 12800*(s*Q) + 640*Q := by rw [PS]; poly
  have Q0 := WQ.pos
  have sQ : Q ≤ s*Q := by
    have := Int.mul_le_mul_of_nonneg_right s1 (Int.le_of_lt Q0); omega
  have QS : 128*S ≤ Q := by rw [hQ]; exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have tQ : t*(128*Q) = 16384*(s*Q) := by rw [hs]; poly
  have r1 : rz p (P*S) = P*S := rz_rep hp ht _ _ W1 PS (by omega) (by omega)
  have z0 : rz p 0 = 0 := by simp [rz, rzn, two_pos]
  have EP : 0 ≤ E*P ∧ 128*(E*P) ≤ 540*Q := by
    have ttt : 128*(t*t) ≤ t*(t*t) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have e : E*P = 500*(t*(t*t)) + 4800*(t*t) + 10240*t := by subst hE hP; poly
    have q : Q = 128*(t*(t*t)) := by subst hQ hS; poly
    omega
  have P2p : 0 ≤ 2*P ∧ 2*P ≤ 2*S ∧ rz p (2*P) = 2*P := by
    refine ⟨by omega, by omega, rz_rep hp ht (100*s+5) (256*t) ((P2.lit 8 rfl).mul Pt) ?_ (by omega) (by omega)⟩
    subst hP; poly
  -- absolute bound for one rounding of any sign
  have ab : ∀ x B, -B ≤ x → x ≤ B → -(129*B) ≤ 128 * rz p x ∧ 128 * rz p x ≤ 129*B := by
    intro x B h1 h2
    by_cases h : 0 ≤ x
    · have := rz_rel hp ht hs s1 x h; omega
    · have := rz_rel hp ht hs s1 (-x) (by omega)
      rw [rz_neg] at this; omega
  have err := rz_err hp ht (E*P) EP.1
  have rem : -(5*S) ≤ rz p (E*P) - E*P ∧ rz p (E*P) - E*P ≤ 5*S := by
    generalize E*P = Y at *
    generalize rz p Y = Z at *
    constructor
    · apply Int.le_of_not_gt; intro g
      have := Int.mul_le_mul_of_nonneg_right (show 5*S ≤ Y - Z by omega) (Int.le_of_lt t0)
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm S t, ← hQ] at this
      omega
    · apply Int.le_of_not_gt; intro g
      have := Int.mul_le_mul_of_nonneg_right (show 5*S ≤ Z - Y by omega) (Int.le_of_lt t0)
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm S t, ← hQ] at this
      omega
  have b1 : ∀ c, ∃ x, uz p c (rz p (E*P)) (-(E*P)) = x ∧ -(6*S) ≤ x ∧ x ≤ 6*S := by
    intro c
    refine ⟨_, rfl, ?_⟩
    unfold uz
    split
    · have := ab (rz p (E*P) + -(E*P)) (5*S) (by omega) (by omega); omega
    · rw [rz_neg, Int.add_right_neg, z0]; omega
  have b2 : ∀ c x, -(6*S) ≤ x → x ≤ 6*S →
      ∃ y, uz p c x (2*P) = y ∧ rz p y = y ∧ -(9*S) ≤ y ∧ y ≤ 9*S := by
    intro c x h1 h2
    have e : uz p c x (2*P) = rz p (x + 2*P) := uz_exact hp ht c P2p.2.2 rfl
    refine ⟨_, rfl, ?_⟩
    rw [e]
    have := ab (x + 2*P) (8*S) (by omega) (by omega)
    exact ⟨rz_idem hp ht _, by omega, by omega⟩
  have b3 : ∀ c y, -(9*S) ≤ y → y ≤ 9*S → uz p c y (-(P*S)) = -(P*S) := by
    intro c y h1 h2
    refine uz_exact hp ht c (by rw [rz_neg, r1]) ?_
    have e : y + -(P*S) = -(P*S - y) := by omega
    rw [e, rz_neg]
    congr 1
    conv => rhs; rw [PS]
    exact rz_det hp ht _ _ W1 (by omega) (by omega) (by omega) (by omega)
  have b4 : ∀ c, uz p c (-(P*S)) (P*S) = 0 := fun c => uz_exact hp ht c r1 (by rw [Int.add_left_neg, z0])
  have zE : ∀ c, uz p c (rz p (E*P)) 0 = rz p (E*P) := fun c => uz_zero hp ht c (rz_idem hp ht _)
  have sw : S*P = P*S := Int.mul_comm _ _
  simp only [dotz, rep8, Int.neg_mul, Int.one_mul, Int.zero_mul, sw, uz_first hp ht, zE]
  obtain ⟨x, hx, x1, x2⟩ := b1 (c (0+1+1))
  rw [hx]
  obtain ⟨y, hy, y0, y1, y2⟩ := b2 (c (0+1+1+1)) x x1 x2
  rw [hy, uz_zero hp ht _ y0, uz_zero hp ht _ y0, b3 _ y y1 y2, b4]

/-- The second curvature is larger than 96 P t, here multiplied by 128 t². -/
theorem second_curvature (c : Nat → Bool) {P Q q1 y : Int} (P0 : 0 < P) (Q0 : 0 < Q) (S0 : 0 ≤ P)
    (h1 : 127*Q ≤ q1) (y0 : 0 ≤ y) (h3 : y ≤ 5*Q) :
    96*(P*Q) ≤ dotz p c 0 0 (rep8 P) [q1, 0, -y, 2*P, 0, 0, 0, 0] := by
  have PQ : 0 < P*Q := Int.mul_pos P0 Q0
  have m1 : 127*(P*Q) ≤ P*q1 := by
    have := Int.mul_le_mul_of_nonneg_left h1 S0; rwa [Int.mul_left_comm] at this
  have m3 : P*y ≤ 5*(P*Q) := by
    have := Int.mul_le_mul_of_nonneg_left h3 S0; rwa [Int.mul_left_comm P 5] at this
  have m3' : 0 ≤ P*y := Int.mul_nonneg S0 y0
  have m4 : 0 ≤ P*(2*P) := Int.mul_nonneg S0 (by omega)
  have d1 := rz_rel hp ht hs s1 (P*q1) (by omega)
  have b2 : ∀ c, 118*(P*Q) ≤ uz p c (rz p (P*q1)) (-(P*y)) := by
    intro c
    have y1 := rz_rel hp ht hs s1 (P*y) m3'
    unfold uz
    split
    · have := rz_rel hp ht hs s1 (rz p (P*q1) + -(P*y)) (by omega); omega
    · rw [rz_neg]
      have := rz_rel hp ht hs s1 (rz p (P*q1) + -(rz p (P*y))) (by omega); omega
  have b3 : ∀ c x, 118*(P*Q) ≤ x → ∃ z, uz p c x (P*(2*P)) = z ∧ rz p z = z ∧ 96*(P*Q) ≤ z := by
    intro c x hx
    refine ⟨_, rfl, ?_⟩
    have y1 := rz_rel hp ht hs s1 (P*(2*P)) m4
    unfold uz
    split
    · have := rz_rel hp ht hs s1 (x + P*(2*P)) (by omega)
      exact ⟨rz_idem hp ht _, by omega⟩
    · have := rz_rel hp ht hs s1 (x + rz p (P*(2*P))) (by omega)
      exact ⟨rz_idem hp ht _, by omega⟩
  simp only [dotz, rep8, Int.mul_zero, Int.mul_neg, uz_first hp ht]
  rw [uz_zero hp ht _ (rz_idem hp ht _)]
  obtain ⟨z, hz, z0, z1⟩ := b3 (c (0+1+1+1)) _ (b2 (c (0+1+1)))
  rw [hz, uz_zero hp ht _ z0, uz_zero hp ht _ z0, uz_zero hp ht _ z0, uz_zero hp ht _ z0]
  exact z1
end

/-- x and r return to their old values. U is a power of two that serves as the scale,
    a/(S U t) is the stored step length. -/
theorem absorbed {p : Nat} (hp : 1 ≤ p) {t s : Int} (ht : t = 2^p) (hs : t = 128 * s) (s1 : 1 ≤ s)
    (cx cr : Nat → Bool) {S P Q R U a q1 y : Int} (hS : S = 128*(t*t))
    (hP : P = 100*(t*t)+640*t) (hR : R = 20*t+64) (hQ : Q = t*S) (hU : P2 U) (a0 : 0 ≤ a)
    (ha : 1536*(a*S) ≤ 129*U)
    (q0 : 0 ≤ q1) (h1 : q1 ≤ 134*Q) (y0 : 0 ≤ y) (h3 : y ≤ 5*Q) :
    axpyz p cx 0 (rep8 (4*(U*t))) a (rep8 P) = rep8 (4*(U*t)) ∧
    axpyz p cr 0 [-R*(U*t), 1*(U*t), R*(U*t), -7*(U*t), 1*(U*t), 1*(U*t), 1*(U*t), 1*(U*t)] (-a)
      [q1, 0, -y, 2*P, 0, 0, 0, 0] =
      [-R*(U*t), 1*(U*t), R*(U*t), -7*(U*t), 1*(U*t), 1*(U*t), 1*(U*t), 1*(U*t)] := by
  have Pt : P2 t := ⟨p, ht⟩
  have t0 : 0 ≤ t := by omega
  have tt : 128*t ≤ t*t := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have W8 : P2 (8*U) := (P2.lit 3 rfl).mul hU
  have W32 : P2 (32*(U*t)) := (P2.lit 5 rfl).mul (hU.mul Pt)
  have WUt := hU.mul Pt
  have U0 := hU.pos
  have Ut0 := WUt.pos
  -- a P t ≤ (105/128) a S t, and a S t is small
  have aP : 0 ≤ a*P ∧ 128*(a*P) ≤ 105*(a*S) := by
    refine ⟨Int.mul_nonneg a0 (by omega), ?_⟩
    have := Int.mul_le_mul_of_nonneg_left (show 128*P ≤ 105*S by omega) a0
    rwa [Int.mul_left_comm, Int.mul_left_comm a 105] at this
  have aS : 0 ≤ a*S := Int.mul_nonneg a0 (by omega)
  have aQ : 1536*(a*Q) ≤ 129*(U*t) := by
    have := Int.mul_le_mul_of_nonneg_right ha t0
    have e : a*Q = a*S*t := by rw [hQ]; ac_rfl
    rw [e]; simp only [Int.mul_assoc] at this ⊢; exact this
  have aq : 0 ≤ a*q1 ∧ a*q1 ≤ 134*(a*Q) := by
    refine ⟨Int.mul_nonneg a0 q0, ?_⟩
    have := Int.mul_le_mul_of_nonneg_left h1 a0
    rwa [Int.mul_left_comm] at this
  have ay : 0 ≤ a*y ∧ a*y ≤ 5*(a*Q) := by
    refine ⟨Int.mul_nonneg a0 y0, ?_⟩
    have := Int.mul_le_mul_of_nonneg_left h3 a0
    rwa [Int.mul_left_comm a 5] at this
  have ap : a*(2*P) = 2*(a*P) := Int.mul_left_comm _ _ _
  have e4 : 4*(U*t) = (64*s)*(8*U) := by rw [hs]; poly
  have eR : R*(U*t) = (80*s+2)*(32*(U*t)) := by
    have : R = (80*s+2)*32 := by omega
    rw [this, Int.mul_assoc]
  have e7 : 7*(U*t) = (112*s)*(8*U) := by rw [hs]; poly
  have k4 : ∀ c, uz p c (4*(U*t)) (a*P) = 4*(U*t) := fun c =>
    uz_absorb hp ht hs s1 c _ _ W8 e4 (by omega) (by omega) aP.1 (by omega)
  have k1 : ∀ c, uz p c (-(R*(U*t))) (-(a*q1)) = -(R*(U*t)) := fun c => by
    rw [uz_neg hp ht hs s1, uz_absorb hp ht hs s1 c _ _ W32 eR (by omega) (by omega) aq.1 (by omega)]
  have k3 : ∀ c, uz p c (R*(U*t)) (a*y) = R*(U*t) := fun c =>
    uz_absorb hp ht hs s1 c _ _ W32 eR (by omega) (by omega) ay.1 (by omega)
  have k7 : ∀ c, uz p c (-(7*(U*t))) (-(a*(2*P))) = -(7*(U*t)) := fun c => by
    rw [uz_neg hp ht hs s1, uz_absorb hp ht hs s1 c _ _ W8 e7 (by omega) (by omega) (by omega) (by omega)]
  have k0 : ∀ c, uz p c (U*t) 0 = U*t := fun c =>
    uz_zero hp ht c (rz_rep hp ht 1 _ WUt (by omega) (by omega) (by omega))
  constructor
  · simp only [axpyz, rep8, k4]
  · simp only [axpyz, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_zero, Int.neg_zero, k1, k3, k7, k0]

theorem VL_scale {K : Int} (j : Nat) : ∀ {x : Vec} {n : List Int}, VL K x n →
    VL (K+j) x (n.map (· * 2^j))
  | [], [], _ => trivial
  | _::_, _::_, h => ⟨h.1.scale j, VL_scale j h.2⟩
  | [], _::_, h => h.elim
  | _::_, [], h => h.elim

theorem VL_unscale {K : Int} (j : Nat) : ∀ {x : Vec} {n : List Int},
    VL (K+j) x (n.map (· * 2^j)) → VL K x n
  | [], [], _ => trivial
  | _::_, _::_, h => ⟨h.1.unscale j, VL_unscale j h.2⟩
  | [], _::_, h => h.elim
  | _::_, [], h => h.elim

theorem VL.cast {K L : Int} {x : Vec} {m n : List Int} (h : VL K x m) (e : K = L) (f : m = n) : VL L x n := by
  subst e f; exact h

section
variable {p : Nat} (hp : 1 ≤ p) {t s : Int} (ht : t = 2^p) (hs : t = 128 * s) (s1 : 1 ≤ s)
include hp ht hs s1

/-- The entries of the state `target` have exactly the values in the theorem. -/
theorem V_target : VL 0 (target p).x (rep8 (512*(t*t))) ∧
    VL 0 (target p).r [-(20*t+64), 1, 20*t+64, -7, 1, 1, 1, 1] ∧
    VL 0 (target p).h (rep8 (100*(t*t)+640*t)) ∧ V 0 (target p).rho (8*(100*(t*t)+640*t)) ∧
    CL p (target p).x ∧ CL p (target p).r ∧ CL p (target p).h ∧ Canon p (target p).rho := by
  have Pt : P2 t := ⟨p, ht⟩
  have ts : t*t = 128*(t*s) := by rw [Int.mul_comm t s, ← Int.mul_assoc, ← hs]
  have num : ∀ m, rz p m = m → V 0 (num p m) m := fun m h => by
    have := V_num p hp m; rwa [h] at this
  have can : ∀ m, Canon p (FixedCG.num p m) := fun m => rn_canon p hp _ _ _
  have small := rz_small hp ht hs s1
  have x := num (512*(t*t)) (rz_rep hp ht 1 (512*(t*t)) ((P2.lit 9 rfl).mul (Pt.mul Pt)) (by omega) (by omega) (by omega))
  have rR : rz p (20*t+64) = 20*t+64 := rz_rep hp ht (80*s+2) 32 (P2.lit 5 rfl) (by omega) (by omega) (by omega)
  have R := num _ rR
  have R' := num (-(20*t+64)) (by rw [rz_neg, rR])
  have o := num _ (small 1 (by omega))
  have o7 := num _ (small (-7) (by omega))
  have h := num _ (rz_rep hp ht (100*s+5) (128*t) ((P2.lit 7 rfl).mul Pt) (n := 100*(t*t)+640*t) (by poly)
    (by omega) (by omega))
  have rho := num _ (rz_rep hp ht (100*s+5) (1024*t) ((P2.lit 10 rfl).mul Pt) (n := 8*(100*(t*t)+640*t)) (by poly)
    (by omega) (by omega))
  unfold target
  simp only [← ht]
  exact ⟨⟨x,x,x,x,x,x,x,x,trivial⟩, ⟨R',o,R,o7,o,o,o,o,trivial⟩, ⟨h,h,h,h,h,h,h,h,trivial⟩, rho,
    ⟨can _,can _,can _,can _,can _,can _,can _,can _,trivial⟩,
    ⟨can _,can _,can _,can _,can _,can _,can _,can _,trivial⟩,
    ⟨can _,can _,can _,can _,can _,can _,can _,can _,trivial⟩, can _⟩

/-- A state with these values is the state `target`. -/
theorem eq_target {x r h : Vec} {rho : Bin} (hx : VL 0 x (rep8 (512*(t*t))))
    (hr : VL 0 r [-(20*t+64), 1, 20*t+64, -7, 1, 1, 1, 1])
    (hh : VL 0 h (rep8 (100*(t*t)+640*t))) (hrho : V 0 rho (8*(100*(t*t)+640*t)))
    (cx : CL p x) (cr : CL p r) (ch : CL p h) (crho : Canon p rho) :
    (⟨x, r, h, rho⟩ : State) = target p := by
  obtain ⟨a, b, c, d, e, f, g, i⟩ := V_target hp ht hs s1
  have h1 := VL_ext hp cx e hx a
  have h2 := VL_ext hp cr f hr b
  have h3 := VL_ext hp ch g hh c
  have h4 := canon_ext crho i hrho d hp
  rw [h1, h2, h3, h4]
end

section
variable {p : Nat} (hp : 1 ≤ p) {t s : Int} (ht : t = 2^p) (hs : t = 128 * s) (s1 : 1 ≤ s)
include hp ht hs s1

/-- The start: x = 0, r = h = b, rho = 8. -/
theorem V_start (c0 : Nat → Bool) : VL 0 (start p c0).x (rep8 0) ∧ VL 0 (start p c0).r (rep8 1) ∧
    VL 0 (start p c0).h (rep8 1) ∧ V 0 (start p c0).rho 8 := by
  have small := rz_small hp ht hs s1
  have z : V 0 (num p 0) 0 := by have := V_num p hp 0; rwa [small 0 (by omega)] at this
  have o : V 0 (num p 1) 1 := by have := V_num p hp 1; rwa [small 1 (by omega)] at this
  have b : VL 0 (rhs p) (rep8 1) := ⟨o,o,o,o,o,o,o,o,trivial⟩
  refine ⟨⟨z,z,z,z,z,z,z,z,trivial⟩, b, b, ?_⟩
  have := V_dot hp c0 b b (M := 0) (by omega)
  refine this.cast rfl ?_
  have a : ∀ n : Int, 0 ≤ n → n ≤ 100 → ∀ c, uz p c n 1 = n + 1 := fun n h1 h2 c =>
    uz_exact hp ht c (small 1 (by omega)) (small _ (by omega))
  have a0 := a 0 (by omega) (by omega)
  have a1 := a 1 (by omega) (by omega)
  have a2 := a 2 (by omega) (by omega)
  have a3 := a 3 (by omega) (by omega)
  have a4 := a 4 (by omega) (by omega)
  have a5 := a 5 (by omega) (by omega)
  have a6 := a 6 (by omega) (by omega)
  have a7 := a 7 (by omega) (by omega)
  simp only [Int.reduceAdd] at a0 a1 a2 a3 a4 a5 a6 a7
  simp only [dotz, rep8, Int.mul_one, a0, a1, a2, a3, a4, a5, a6, a7]

theorem first_step (c0 : Nat → Bool) (c : Choice) :
    step p c (start p c0) = target p ∧ 0 < (curvature p c (start p c0)).m ∧ 0 < (start p c0).rho.m := by
  obtain ⟨hx, hr, hh, hrho⟩ := V_start hp ht hs s1 c0
  generalize start p c0 = S0 at *
  have small := rz_small hp ht hs s1
  have z0 := small 0 (by omega)
  have Pt : P2 t := ⟨p, ht⟩
  have ts : t*t = 128*(t*s) := by rw [Int.mul_comm t s, ← Int.mul_assoc, ← hs]
  have WS : P2 (128*(t*t)) := (P2.lit 7 rfl).mul (Pt.mul Pt)
  -- q = A h
  have q := V_mulVec hp c.q hh (M := ((2*p+7 : Nat) : Int)) (by omega) 0 (V_matrix hp ht hs s1)
  rw [rows hp ht hs s1 c.q (rz_rep hp ht 1 _ WS (by omega) (by omega) (by omega))
    (rz_rep hp ht 2 _ WS (by omega) (by omega) (by omega)) (small _ (by omega)),
    (first_rows hp ht hs s1 (c.q 0) (c.q 7) rfl rfl).1, (first_rows hp ht hs s1 (c.q 0) (c.q 7) rfl rfl).2,
    Int.mul_one, E_rep hp ht hs s1] at q
  -- D = d
  have D := V_dot hp c.D hh q (M := ((2*p+7 : Nat) : Int)) (by omega)
  have eD : dotz p c.D 0 0 (rep8 1) [5*t+16, 0, -(5*t+16), 2*1, 0, 0, 0, 0] = 2 := by
    have rE := E_rep hp ht hs s1
    have zz := fun (c : Bool) (n : Int) (h : rz p n = n) => uz_zero hp ht c h
    have a3 : ∀ c, uz p c (5*t+16) (-(5*t+16)) = 0 := fun c => uz_exact hp ht c (by rw [rz_neg, rE]) (by
      rw [Int.add_right_neg, z0])
    have r2 := small 2 (by omega)
    simp only [dotz, rep8, Int.one_mul, Int.mul_one, uz_first hp ht, rE, zz, a3, z0, r2]
  rw [eD] at D
  refine ⟨?_, V_sign D (by omega), V_sign hrho (by omega)⟩
  have α := V_div hp hrho D (c := 4) (by omega) (by omega)
  rw [small 4 (by omega)] at α
  have α0 : V 0 (div p S0.rho (curvature p c S0)) (512*(t*t)) := by
    refine (α.scale (2*p+7)).cast (by omega) ?_
    rw [S_pow ht]; omega
  have x := V_axpy hp c.x α0 (M := 0) (by omega) 0 hx hh
  have r := V_axpy hp c.r (V_neg α) (M := 0) (by omega) 0 hr q
  have rx : rz p (512*(t*t)) = 512*(t*t) :=
    rz_rep hp ht 1 (512*(t*t)) ((P2.lit 9 rfl).mul (Pt.mul Pt)) (by omega) (by omega) (by omega)
  have ex : axpyz p c.x 0 (rep8 0) (512*(t*t)) (rep8 1) = rep8 (512*(t*t)) := by
    simp only [axpyz, rep8, Int.mul_one, uz_first hp ht, rx]
  have er : axpyz p c.r 0 (rep8 1) (-4) [5*t+16, 0, -(5*t+16), 2*1, 0, 0, 0, 0] =
      [-(20*t+64), 1, 20*t+64, -7, 1, 1, 1, 1] := by
    have e1 : (-4:Int)*(5*t+16) = -(20*t+64) := by omega
    have e2 : (-4:Int)*(-(5*t+16)) = 20*t+64 := by omega
    have e3 : (-4:Int)*(2*1) = -8 := rfl
    have W : P2 (32:Int) := P2.lit 5 rfl
    have eR : 20*t+64 = (80*s+2)*32 := by omega
    have rR : rz p (20*t+64) = 20*t+64 := rz_rep hp ht (80*s+2) 32 W eR (by omega) (by omega)
    have k1 : ∀ c, uz p c 1 (-(20*t+64)) = -(20*t+64) := fun c => uz_exact hp ht c (by rw [rz_neg, rR]) (by
      have : 1 + -(20*t+64) = -(20*t+64-1) := by omega
      rw [this, rz_neg, eR]
      congr 1
      exact rz_det hp ht _ _ W (by omega) (by omega) (by omega) (by omega))
    have k2 : ∀ c, uz p c 1 (20*t+64) = 20*t+64 := fun c => uz_exact hp ht c rR (by
      rw [eR]
      exact rz_det hp ht _ _ W (by omega) (by omega) (by omega) (by omega))
    have k3 : ∀ c, uz p c 1 (-8) = -7 := fun c => uz_exact hp ht c (small _ (by omega)) (by
      have : (1:Int) + -8 = -7 := rfl
      rw [this]; exact small _ (by omega))
    have k0 : ∀ c, uz p c 1 0 = 1 := fun c => uz_zero hp ht c (small _ (by omega))
    simp only [axpyz, rep8, e1, e2, e3, Int.mul_zero, k1, k2, k3, k0]
  rw [ex] at x
  rw [er] at r
  have T := tail hp ht hs s1 c.n c.h (H := 1) (k := 100*(t*t)+640*t) rfl rfl (by omega)
    (rz_rep hp ht (100*s+5) (128*t) ((P2.lit 7 rfl).mul Pt) (by poly) (by omega) (by omega)) (by omega) r hh hrho
  exact eq_target hp ht hs s1 x r T.2 T.1 (axpy_canon hp _ _ _ _ _) (axpy_canon hp _ _ _ _ _)
    (axpy_canon hp _ _ _ _ _) (dotFrom_canon hp _ _ _ _ _ (Or.inl rfl))

theorem second_step (c : Choice) :
    step p c (target p) = target p ∧ 0 < (curvature p c (target p)).m ∧ 0 < (target p).rho.m := by
  obtain ⟨hx, hr, hh, hrho, -, -, -, -⟩ := V_target hp ht hs s1
  obtain ⟨S0, hT⟩ : ∃ S0, S0 = target p := ⟨_, rfl⟩
  rw [← hT] at hx hr hh hrho ⊢
  have small := rz_small hp ht hs s1
  have Pt : P2 t := ⟨p, ht⟩
  have t0 : 0 < t := by omega
  have tt : 128*t ≤ t*t := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have ts : t*t = 128*(t*s) := by rw [Int.mul_comm t s, ← Int.mul_assoc, ← hs]
  obtain ⟨S, hS⟩ : ∃ S, S = 128*(t*t) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 100*(t*t)+640*t := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 5*t+16 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = t*S := ⟨_, rfl⟩
  have WS : P2 S := by rw [hS]; exact (P2.lit 7 rfl).mul (Pt.mul Pt)
  have Q0 : 0 < Q := by rw [hQ]; exact (Pt.mul WS).pos
  have P0 : 0 < P := by omega
  have hP' : P = (100*s+5)*(128*t) := by subst hP; poly
  rw [← hP] at hh hrho
  have M := V_matrix hp ht hs s1
  rw [← hS, ← hE] at M
  -- q = A h
  have q := V_mulVec hp c.q hh (M := ((2*p+7 : Nat) : Int)) (by omega) 0 M
  have W1 : P2 (128*t) := (P2.lit 7 rfl).mul Pt
  have r1 : rz p (S*P) = S*P := rz_rep hp ht (100*s+5) (S*(128*t)) (WS.mul W1) (by rw [hP']; ac_rfl)
    (by omega) (by omega)
  have r2 : rz p (2*(S*P)) = 2*(S*P) := rz_rep hp ht (100*s+5) (2*(S*(128*t))) ((P2.lit 1 rfl).mul (WS.mul W1))
    (by rw [hP']; ac_rfl) (by omega) (by omega)
  have r3 : rz p (2*P) = 2*P := rz_rep hp ht (100*s+5) (2*(128*t)) ((P2.lit 1 rfl).mul W1)
    (by rw [hP']; ac_rfl) (by omega) (by omega)
  rw [rows hp ht hs s1 c.q r1 r2 r3, second_row8 hp ht hs s1 (c.q 7) hS hE hP hQ] at q
  have b1 := second_row1 hp ht hs s1 (c.q 0) hS hE hP hQ
  generalize dotz p (c.q 0) 0 0 [3*S, -2*S, -1*S, 0, 0, 0, 0, E] (rep8 P) = q1 at *
  have by3 : 0 ≤ rz p (E*P) ∧ rz p (E*P) ≤ 5*Q := by
    have EP : 0 ≤ E*P ∧ 128*(E*P) ≤ 540*Q := by
      have ttt : 128*(t*t) ≤ t*(t*t) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have e : E*P = 500*(t*(t*t)) + 4800*(t*t) + 10240*t := by subst hE hP; poly
      have q : Q = 128*(t*(t*t)) := by subst hQ hS; poly
      omega
    have := rz_rel hp ht hs s1 _ EP.1
    exact ⟨rz_nonneg hp ht _ EP.1, by omega⟩
  generalize rz p (E*P) = y at *
  have D := V_dot hp c.D hh q (M := ((2*p+7 : Nat) : Int)) (by omega)
  have bD := second_curvature hp ht hs s1 c.D P0 Q0 (Int.le_of_lt P0) b1.1 by3.1 by3.2
  generalize dotz p c.D 0 0 (rep8 P) [q1, 0, -y, 2*P, 0, 0, 0, 0] = Dz at *
  have PQ : 0 < P*Q := Int.mul_pos P0 Q0
  refine ⟨?_, V_sign D (by omega), V_sign hrho (by omega)⟩
  -- the step length
  obtain ⟨J, a, a0, α, ba⟩ := V_div_upper hp hrho D (by omega) (by omega)
  rw [← ht] at ba
  have hU : P2 ((2:Int)^J) := ⟨J, rfl⟩
  have ha : 1536*(a*t*S) ≤ 129*2^J := by
    have U0 := hU.pos
    generalize (2:Int)^J = U at *
    have h1 : a*(96*(P*Q))*t ≤ a*Dz*t :=
      Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left bD (Int.le_of_lt a0)) (Int.le_of_lt t0)
    have h2 : (12*(a*Q)*t) * (8*P) ≤ (U*(t+1)) * (8*P) := by
      have e1 : (12*(a*Q)*t) * (8*P) = a*(96*(P*Q))*t := by
        have : (96:Int) = 12*8 := rfl
        rw [this]; ac_rfl
      have e2 : (U*(t+1)) * (8*P) = 8*P*U*(t+1) := by ac_rfl
      rw [e1, e2]; exact Int.le_trans h1 ba
    have h3 := Int.le_of_mul_le_mul_right h2 (by omega)
    have h4 : 128*U ≤ U*t := by
      rw [Int.mul_comm U t]; exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt U0)
    have h5 : (1536*(a*Q))*t ≤ (129*U)*t := by
      have e1 : (1536*(a*Q))*t = 128*(12*(a*Q)*t) := by
        have : (1536:Int) = 128*12 := rfl
        rw [this]; ac_rfl
      rw [e1, Int.mul_assoc 129]
      rw [Int.mul_add, Int.mul_one] at h3
      omega
    have h6 := Int.le_of_mul_le_mul_right h5 t0
    have e : a*t*S = a*Q := by rw [hQ, Int.mul_assoc]
    rwa [e]
  have e2 : (2:Int)^(J+p) = 2^J*t := by rw [ipow_add, ← ht]
  have α' := α.scale p
  rw [← ht] at α'
  -- x and r on the finer scale
  have xs : VL (0 - ((2*p+7 : Nat) : Int) + J + p) S0.x (rep8 (4*(2^J*t))) := by
    have h1 : VL (0 - ((2*p+7 : Nat) : Int)) S0.x (rep8 4) := by
      apply VL_unscale (2*p+7)
      refine hx.cast (by omega) ?_
      have : 4 * (2:Int)^(2*p+7) = 512*(t*t) := by rw [S_pow ht]; omega
      simp only [rep8, List.map, this]
    refine (VL_scale (J+p) h1).cast (by omega) ?_
    simp only [rep8, List.map, e2]
  have rs := (VL_scale (J+p) hr)
  simp only [List.map, e2] at rs
  obtain ⟨R, hR⟩ : ∃ R, R = 20*t+64 := ⟨_, rfl⟩
  rw [← hR] at rs
  have ab := absorbed hp ht hs s1 c.x c.r hS hP hR hQ hU
    (Int.mul_nonneg (Int.le_of_lt a0) (Int.le_of_lt t0)) ha (by omega) b1.2 by3.1 by3.2
  have x := V_axpy hp c.x α' (by omega) 0 xs hh
  rw [ab.1] at x
  have r := V_axpy hp c.r (V_neg α') (M := 0 + ((J+p : Nat) : Int)) (by omega) 0 rs q
  rw [ab.2] at r
  -- back to the scale 0
  have x0 : VL 0 (axpy p c.x 0 S0.x (div p S0.rho (curvature p c S0)) S0.h) (rep8 (512*(t*t))) := by
    have h1 : VL (0 - ((2*p+7 : Nat) : Int)) (axpy p c.x 0 S0.x (div p S0.rho (curvature p c S0)) S0.h) (rep8 4) := by
      apply VL_unscale (J+p)
      refine x.cast (by omega) ?_
      simp only [rep8, List.map, e2]
    refine (VL_scale (2*p+7) h1).cast (by omega) ?_
    have : 4 * (2:Int)^(2*p+7) = 512*(t*t) := by rw [S_pow ht]; omega
    simp only [rep8, List.map, this]
  have r0 : VL 0 (axpy p c.r 0 S0.r (neg (div p S0.rho (curvature p c S0))) (prod p c S0))
      [-R, 1, R, -7, 1, 1, 1, 1] := by
    apply VL_unscale (J+p)
    refine r.cast rfl ?_
    simp only [List.map, e2]
  have T := tail hp ht hs s1 c.n c.h (H := P) (k := 1) hR hP (by omega) (small 1 (by omega)) P0 r0 hh hrho
  rw [hR] at r0
  rw [hP] at T
  exact (eq_target hp ht hs s1 x0 r0 T.2 T.1 (axpy_canon hp _ _ _ _ _) (axpy_canon hp _ _ _ _ _)
    (axpy_canon hp _ _ _ _ _) (dotFrom_canon hp _ _ _ _ _ (Or.inl rfl))).trans hT.symm
end

/-- Main theorem. For every precision p ≥ 7, every choice between fused and separate
    multiply-adds, also different ones in every step, and every number n of steps:
    the state after n+1 steps is `target p`; the residual norm rho and the computed
    curvature, which are the two divisors, are positive in every step. -/
theorem frozen (p : Nat) (hp : 7 ≤ p) (c0 : Nat → Bool) (c : Nat → Choice) (n : Nat) :
    run p c0 c (n+1) = target p ∧
    0 < (run p c0 c n).rho.m ∧ 0 < (curvature p (c n) (run p c0 c n)).m := by
  have hp1 : 1 ≤ p := by omega
  have hs : (2:Int)^p = 128 * 2^(p-7) := by
    have : p = 7 + (p-7) := by omega
    conv => lhs; rw [this, ipow_add]
    rfl
  have s1 : (1:Int) ≤ 2^(p-7) := itwo_pos _
  have f := first_step hp1 rfl hs s1 c0
  have g := second_step hp1 rfl hs s1
  induction n with
  | zero => exact ⟨(f (c 0)).1, (f (c 0)).2.2, (f (c 0)).2.1⟩
  | succ n ih =>
    have e : run p c0 c (n+1+1) = step p (c (n+1)) (run p c0 c (n+1)) := rfl
    rw [e, ih.1]
    exact ⟨(g (c (n+1))).1, (g (c (n+1))).2.2, (g (c (n+1))).2.1⟩

/-! The rounding function is rounding to nearest, ties to even, among all p-bit numbers. -/
theorem nearest_multiple {X T w : Int} (k : Int) (hT : 0 < T) (h1 : 2*(w*T) ≤ 2*X + T) (h2 : 2*X ≤ 2*(w*T) + T)
    (tie : (2*(w*T) = 2*X + T ∨ 2*X = 2*(w*T) + T) → w % 2 = 0) :
    (X - w*T).natAbs ≤ (X - k*T).natAbs ∧
    ((X - w*T).natAbs = (X - k*T).natAbs → w = k ∨ w % 2 = 0) := by
  rcases Int.lt_trichotomy k w with h | h | h
  · have := Int.mul_le_mul_of_nonneg_right (show k+1 ≤ w by omega) (Int.le_of_lt hT)
    rw [Int.add_mul, Int.one_mul] at this
    omega
  · subst h; omega
  · have := Int.mul_le_mul_of_nonneg_right (show w+1 ≤ k by omega) (Int.le_of_lt hT)
    rw [Int.add_mul, Int.one_mul] at this
    omega

theorem rn_neg (p : Nat) (n : Int) (d : Nat) (e : Int) (hn : 0 < n) : rn p (-n) d e = neg (rn p n d e) := by
  unfold rn
  by_cases hd : d = 0
  · simp [hd, neg]
  · rw [if_neg (show ¬(-n = 0 ∨ d = 0) by omega), if_neg (show ¬(n = 0 ∨ d = 0) by omega)]
    simp only [Int.natAbs_neg, neg]
    rw [if_pos (show -n < 0 by omega), if_neg (show ¬ n < 0 by omega)]

theorem nearest_core (p : Nat) (hp : 2 ≤ p) (n : Int) (hn : 0 < n) (d : Nat) (hd : 0 < d) (e : Int) (z : Bin)
    (hz : z.m.natAbs ≤ 2^p) : ∃ G0 : Int, ∀ G, G ≤ G0 → G ≤ (rn p n d e).e ∧
    (n * 2^(e-G).toNat - (rn p n d e).m * 2^((rn p n d e).e-G).toNat * d).natAbs ≤
      (n * 2^(e-G).toNat - z.m * 2^(z.e-G).toNat * d).natAbs ∧
    ((n * 2^(e-G).toNat - (rn p n d e).m * 2^((rn p n d e).e-G).toNat * d).natAbs =
      (n * 2^(e-G).toNat - z.m * 2^(z.e-G).toNat * d).natAbs →
      (rn p n d e).m * 2^((rn p n d e).e-G).toNat * d = z.m * 2^(z.e-G).toNat * d ∨ (rn p n d e).m % 2 = 0) := by
  have nn := normal p n.natAbs d (by omega) (by omega) hd _ rfl
  unfold rn
  rw [if_neg (show ¬(n = 0 ∨ d = 0) by omega)]
  simp only [if_neg (show ¬ n < 0 by omega)]
  generalize binade n.natAbs d + 1 - (p:Int) = h at *
  have sp := rhe_spec (n.natAbs * up (-h)) (d * up h) nn.1
  generalize rhe (n.natAbs * up (-h)) (d * up h) = w at *
  have pp := pow_pred (p := p) (by omega)
  have pp2 := pow_pred (p := p-1) (by omega)
  refine ⟨min e (min (e+h) z.e), fun G hG => ⟨by split <;> omega, ?_⟩⟩
  obtain ⟨a, ha⟩ : ∃ a : Nat, (a:Int) = e - G := ⟨(e-G).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Nat, (b:Int) = e + h - G := ⟨(e+h-G).toNat, by omega⟩
  obtain ⟨c, hc, e1, e2⟩ := up_split h b a (by omega)
  -- X = n 2^a and the spacing T = d 2^b
  have hX : n * 2^(e-G).toNat = ((n.natAbs * up (-h) * c : Nat) : Int) := by
    have q1 : (e-G).toNat = a := by omega
    have q2 : (n.natAbs : Int) = n := by omega
    rw [q1, ← icast_pow, e2, Nat.mul_assoc, Int.natCast_mul n.natAbs, q2]
  have hT : (2:Int)^b * d = ((d * up h * c : Nat) : Int) := by
    rw [← icast_pow, e1, ← Int.natCast_mul]; congr 1; ac_rfl
  have hY : (((if w = 2^p then 2^(p-1) else w : Nat) : Int)) *
      2^(e + (if w = 2^p then h+1 else h) - G).toNat * d = w * (2^b * d) := by
    split
    · rename_i hw
      have q : (e + (h+1) - G).toNat = b + 1 := by omega
      have : (w:Int) = 2 * ((2^(p-1) : Nat) : Int) := by omega
      rw [q, Int.pow_succ, this]; ac_rfl
    · have q : (e + h - G).toNat = b := by omega
      rw [q, Int.mul_assoc]
  have par : w % 2 = 0 → ((if w = 2^p then 2^(p-1) else w : Nat) : Int) % 2 = 0 := by
    intro _; split <;> omega
  rw [hY, hX]
  have k0 : ((2^(p-1) : Nat) : Int) * (2^b * d) ≤ ((n.natAbs * up (-h) * c : Nat) : Int) := by
    rw [hT, ← Int.natCast_mul]
    have := Nat.mul_le_mul_right c nn.2.1
    rw [Nat.mul_assoc] at this
    exact Int.ofNat_le.2 this
  have T0 : (0:Int) < 2^b * d := by rw [hT]; exact Int.ofNat_lt.2 (Nat.mul_pos nn.1 hc)
  have sc : 2 * ((w:Int) * (2^b * d)) ≤ 2 * ((n.natAbs * up (-h) * c : Nat) : Int) + 2^b * d ∧
      2 * ((n.natAbs * up (-h) * c : Nat) : Int) ≤ 2 * ((w:Int) * (2^b * d)) + 2^b * d ∧
      ((2 * ((w:Int) * (2^b * d)) = 2 * ((n.natAbs * up (-h) * c : Nat) : Int) + 2^b * d ∨
        2 * ((n.natAbs * up (-h) * c : Nat) : Int) = 2 * ((w:Int) * (2^b * d)) + 2^b * d) → (w:Int) % 2 = 0) := by
    rw [hT, ← Int.natCast_mul]
    generalize n.natAbs * up (-h) = u at *
    generalize d * up h = v at *
    have r1 := Nat.mul_le_mul_right c sp.1
    have r2 := Nat.mul_le_mul_right c sp.2.1
    have r3 : w * (v * c) = w * v * c := (Nat.mul_assoc _ _ _).symm
    have r4 : ∀ x y : Nat, x * c = y * c → x = y := fun x y h => Nat.eq_of_mul_eq_mul_right hc h
    have r5 := r4 (2 * (w*v)) (2*u+v)
    have r6 := r4 (2*u) (2 * (w*v) + v)
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc 2] at r1 r2 r5 r6
    rw [r3]
    refine ⟨by omega, by omega, fun hh => ?_⟩
    have := sp.2.2 (by rcases hh with hh | hh
                       · exact Or.inl (r5 (by omega))
                       · exact Or.inr (r6 (by omega)))
    omega
  generalize ((n.natAbs * up (-h) * c : Nat) : Int) = X at *
  by_cases hze : e + h ≤ z.e
  · -- z is a multiple of the spacing
    have q : (z.e - G).toNat = (z.e - (e+h)).toNat + b := by omega
    have hZ : z.m * 2^(z.e-G).toNat * d = z.m * 2^(z.e - (e+h)).toNat * (2^b * d) := by
      rw [q, ipow_add]; ac_rfl
    rw [hZ]
    have r := nearest_multiple (z.m * 2^(z.e - (e+h)).toNat) T0 sc.1 sc.2.1 sc.2.2
    refine ⟨r.1, fun hh => ?_⟩
    rcases r.2 hh with r | r
    · left; rw [r]
    · right; exact par (by omega)
  · -- z is not larger than the lower end of the binade
    obtain ⟨g, hg⟩ : ∃ g : Nat, (z.e - G).toNat = g := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : Nat, b = g + 1 + f := ⟨b - (g+1), by omega⟩
    have hZ : z.m * 2^g * d ≤ ((2^(p-1) : Nat) : Int) * (2^b * d) := by
      have d0 : (0:Int) ≤ d := by omega
      have g0 := itwo_pos g
      have f0 := itwo_pos f
      have s1 : z.m * (2^g * d) ≤ (2 * ((2^(p-1) : Nat) : Int)) * (2^g * d) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg (Int.le_of_lt g0) d0)
      have s2 : (2 * ((2^(p-1) : Nat) : Int)) * (2^g * d) * 1 ≤ (2 * ((2^(p-1) : Nat) : Int)) * (2^g * d) * 2^f :=
        Int.mul_le_mul_of_nonneg_left (by omega)
          (Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.le_of_lt g0) d0))
      have s3 : ((2^(p-1) : Nat) : Int) * (2^b * d) = (2 * ((2^(p-1) : Nat) : Int)) * (2^g * d) * 2^f := by
        rw [hf, ipow_add, ipow_add]
        have : (2:Int)^1 = 2 := rfl
        rw [this]; ac_rfl
      rw [s3, Int.mul_assoc]; omega
    rw [hg]
    have r := nearest_multiple ((2^(p-1) : Nat) : Int) T0 sc.1 sc.2.1 sc.2.2
    generalize z.m * 2^g * d = Z at *
    generalize hz0 : ((2^(p-1) : Nat) : Int) * (2^b * d) = Z0 at *
    refine ⟨by omega, fun hh => ?_⟩
    rcases r.2 (by omega) with r' | r'
    · left
      have : (w:Int) * (2^b * d) = Z0 := by rw [r']; exact hz0
      omega
    · right; exact par (by omega)

/-- `rn` is rounding to nearest, ties to even. All values are multiplied by d * 2^(-E), with E
    not above any of the exponents, so that they are integers: X is the exact value, Y the
    rounded value and Z any other number with at most p significant bits. Then Y is at least
    as close to X as Z is, and if both are equally close, then Y = Z or Y has an even
    significand. Together with `rn_canon` (the result is a normalised p-bit number). -/
theorem rn_nearest (p : Nat) (hp : 2 ≤ p) (n : Int) (d : Nat) (hd : 0 < d) (e : Int) (z : Bin)
    (hz : z.m.natAbs ≤ 2^p) (E : Int) (h1 : E ≤ e) (h2 : E ≤ (rn p n d e).e) (h3 : E ≤ z.e)
    (X Y Z : Int) (hX : X = n * 2^(e-E).toNat) (hY : Y = (rn p n d e).m * 2^((rn p n d e).e-E).toNat * d)
    (hZ : Z = z.m * 2^(z.e-E).toNat * d) :
    (X - Y).natAbs ≤ (X - Z).natAbs ∧
    ((X - Y).natAbs = (X - Z).natAbs → Y = Z ∨ (rn p n d e).m % 2 = 0) := by
  -- positive values
  have pos : ∀ (n : Int) (z : Bin), 0 < n → z.m.natAbs ≤ 2^p → E ≤ (rn p n d e).e → E ≤ z.e → ∀ X Y Z : Int,
      X = n * 2^(e-E).toNat → Y = (rn p n d e).m * 2^((rn p n d e).e-E).toNat * d →
      Z = z.m * 2^(z.e-E).toNat * d →
      (X - Y).natAbs ≤ (X - Z).natAbs ∧
      ((X - Y).natAbs = (X - Z).natAbs → Y = Z ∨ (rn p n d e).m % 2 = 0) := by
    intro n z hn hz h2 h3 X Y Z hX hY hZ
    obtain ⟨G0, hG0⟩ := nearest_core p hp n hn d hd e z hz
    obtain ⟨-, a, b⟩ := hG0 (min G0 E) (Int.min_le_left _ _)
    generalize rn p n d e = y at *
    obtain ⟨g, hg⟩ : ∃ g : Nat, (g:Int) = E - min G0 E := ⟨(E - min G0 E).toNat, by omega⟩
    have f : ∀ k : Int, E ≤ k → (2:Int)^(k - min G0 E).toNat = 2^(k-E).toNat * 2^g := by
      intro k hk
      have : (k - min G0 E).toNat = (k-E).toNat + g := by omega
      rw [this, ipow_add]
    have gX : n * 2^(e - min G0 E).toNat = X * 2^g := by rw [f _ h1, hX]; ac_rfl
    have gY : y.m * 2^(y.e - min G0 E).toNat * d = Y * 2^g := by rw [f _ h2, hY]; ac_rfl
    have gZ : z.m * 2^(z.e - min G0 E).toNat * d = Z * 2^g := by rw [f _ h3, hZ]; ac_rfl
    have q : ((2:Int)^g).natAbs = 2^g := by rw [← icast_pow]; rfl
    rw [gX, gY, gZ, ← Int.sub_mul, ← Int.sub_mul, Int.natAbs_mul, Int.natAbs_mul, q] at a b
    refine ⟨Nat.le_of_mul_le_mul_right a (two_pos g), fun hh => ?_⟩
    rcases b (by rw [hh]) with r | r
    · exact Or.inl (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (itwo_pos g)) r)
    · exact Or.inr r
  rcases Int.lt_trichotomy n 0 with hn | hn | hn
  · have e0 : rn p n d e = neg (rn p (-n) d e) := by
      have := rn_neg p (-n) d e (by omega)
      rwa [Int.neg_neg] at this
    rw [e0] at h2 hY ⊢
    have r := pos (-n) (neg z) (by omega) (by simpa [neg] using hz) h2 h3 (-X) (-Y) (-Z)
      (by rw [hX, Int.neg_mul]) (by rw [hY]; simp only [neg, Int.neg_mul, Int.neg_neg])
      (by rw [hZ]; simp only [neg, Int.neg_mul])
    refine ⟨by omega, fun hh => ?_⟩
    rcases r.2 (by omega) with r | r
    · left; omega
    · right; simp only [neg]; omega
  · have e0 : rn p n d e = ⟨0,0⟩ := by unfold rn; rw [if_pos (Or.inl hn)]
    rw [e0] at hY ⊢
    have : X = 0 := by rw [hX, hn]; simp
    have : Y = 0 := by rw [hY]; simp
    exact ⟨by omega, fun _ => Or.inr rfl⟩
  · exact pos n z hn hz h2 h3 X Y Z hX hY hZ

/-! Positive definiteness and the true residual, for the exact integer matrix 128 t² A. -/
def sdot : List Int → List Int → Int
  | a::x, b::y => a*b + sdot x y
  | _, _ => 0

/-- The products of the rows with z, exactly. -/
def apply (A : List (List Int)) (z : List Int) : List Int := A.map (fun r => sdot r z)

/-- The completion of squares of the paper, multiplied by (128 t²)². It is an identity of
    polynomials, hence it also holds over the reals. -/
theorem square_completion (S E z1 z2 z3 z4 z5 z6 z7 z8 : Int) :
    S * sdot [z1,z2,z3,z4,z5,z6,z7,z8] (apply (matz S E) [z1,z2,z3,z4,z5,z6,z7,z8]) =
      2*((S*(z2-z1))*(S*(z2-z1))) + (S*(z1-z3)+E*z8)*(S*(z1-z3)+E*z8) + (S*(z3-z4))*(S*(z3-z4)) +
      (S*(z4-z5)+2*z8)*(S*(z4-z5)+2*z8) + (S*(z5-z6)+2*z8)*(S*(z5-z6)+2*z8) +
      (S*(z6-z7)+2*z8)*(S*(z6-z7)+2*z8) + (S*(z7-z8)+2*z8)*(S*(z7-z8)+2*z8) + (4*S-E*E-16)*(z8*z8) := by
  simp only [apply, matz, List.map, sdot, Int.zero_mul, Int.zero_add, Int.add_zero]
  poly

theorem sq_nonneg (a : Int) : 0 ≤ a*a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem sq_eq_zero {a : Int} (h : a*a ≤ 0) : a = 0 := by
  have := sq_nonneg a
  rcases Int.mul_eq_zero.1 (show a*a = 0 by omega) with h | h <;> exact h

theorem positive_definite (p : Nat) (hp : 7 ≤ p) (z1 z2 z3 z4 z5 z6 z7 z8 : Int)
    (h : ¬(z1 = 0 ∧ z2 = 0 ∧ z3 = 0 ∧ z4 = 0 ∧ z5 = 0 ∧ z6 = 0 ∧ z7 = 0 ∧ z8 = 0)) :
    0 < sdot [z1,z2,z3,z4,z5,z6,z7,z8]
      (apply (matz (128*(2^p*2^p)) (5*2^p+16)) [z1,z2,z3,z4,z5,z6,z7,z8]) := by
  obtain ⟨t, ht⟩ : ∃ t : Int, t = 2^p := ⟨_, rfl⟩
  have t128 : 128 ≤ t := by
    have : p = 7 + (p-7) := by omega
    have := itwo_pos (p-7)
    rw [ht, ‹p = 7 + (p-7)›, ipow_add]
    have : (2:Int)^7 = 128 := rfl
    omega
  rw [← ht]
  have tt : 128*t ≤ t*t := Int.mul_le_mul_of_nonneg_right t128 (by omega)
  have key := square_completion (128*(t*t)) (5*t+16) z1 z2 z3 z4 z5 z6 z7 z8
  have C : 0 < 4*(128*(t*t)) - (5*t+16)*(5*t+16) - 16 := by poly
  have S0 : 0 < 128*(t*t) := by omega
  generalize 4*(128*(t*t)) - (5*t+16)*(5*t+16) - 16 = C at *
  generalize 128*(t*t) = S at *
  generalize sdot _ _ = q at *
  apply Int.lt_of_not_ge
  intro g
  have hq : S*q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt S0) g
  have s1 := sq_nonneg (S*(z2-z1))
  have s2 := sq_nonneg (S*(z1-z3)+(5*t+16)*z8)
  have s3 := sq_nonneg (S*(z3-z4))
  have s4 := sq_nonneg (S*(z4-z5)+2*z8)
  have s5 := sq_nonneg (S*(z5-z6)+2*z8)
  have s6 := sq_nonneg (S*(z6-z7)+2*z8)
  have s7 := sq_nonneg (S*(z7-z8)+2*z8)
  have s8 := Int.mul_nonneg (Int.le_of_lt C) (sq_nonneg z8)
  have z8z : z8 = 0 := by
    apply sq_eq_zero
    apply Int.le_of_not_gt; intro l
    have := Int.mul_pos C l
    omega
  have r1 := sq_eq_zero (a := S*(z2-z1)) (by omega)
  have r2 := sq_eq_zero (a := S*(z1-z3)+(5*t+16)*z8) (by omega)
  have r3 := sq_eq_zero (a := S*(z3-z4)) (by omega)
  have r4 := sq_eq_zero (a := S*(z4-z5)+2*z8) (by omega)
  have r5 := sq_eq_zero (a := S*(z5-z6)+2*z8) (by omega)
  have r6 := sq_eq_zero (a := S*(z6-z7)+2*z8) (by omega)
  have r7 := sq_eq_zero (a := S*(z7-z8)+2*z8) (by omega)
  have cancel : ∀ x, S*x = 0 → x = 0 := fun x hx => by
    rcases Int.mul_eq_zero.1 hx with h | h
    · omega
    · exact h
  subst z8z
  simp only [Int.mul_zero, Int.add_zero] at r1 r2 r3 r4 r5 r6 r7
  have := cancel _ r1
  have := cancel _ r2
  have := cancel _ r3
  have := cancel _ r4
  have := cancel _ r5
  have := cancel _ r6
  have := cancel _ r7
  omega

/-- b - A x for the frozen x, exactly: S(b - A x) = S(1-R, 1, 1+R, -7, 1, 1, 1, -7). -/
theorem true_residual (t S : Int) (hS : S = 128*(t*t)) :
    (apply (matz S (5*t+16)) (rep8 (512*(t*t)))).map (fun a => S*1 - a) =
      [S*(1-(20*t+64)), S*1, S*(1+(20*t+64)), S*(-7), S*1, S*1, S*1, S*(-7)] := by
  have e : 512*(t*t) = 4*S := by omega
  rw [e]
  simp only [apply, matz, rep8, List.map, sdot, List.cons.injEq, and_true, Int.zero_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> poly

/-! Direct evaluation in the kernel, independent of the general proof. -/
set_option maxHeartbeats 4000000

/-- Ties go to the even significand, in both directions, also for negative numbers. -/
theorem ties : rn 3 9 1 0 = ⟨4,1⟩ ∧ rn 3 11 1 0 = ⟨6,1⟩ ∧ rn 3 13 1 0 = ⟨6,1⟩ ∧ rn 3 15 1 0 = ⟨4,2⟩ ∧
    rn 3 (-9) 1 0 = ⟨-4,1⟩ ∧ rn 3 (-11) 1 0 = ⟨-6,1⟩ ∧ rn 3 1 3 0 = ⟨5,-4⟩ ∧ rn 3 2 3 0 = ⟨5,-3⟩ := by
  decide +kernel

/-- The same choice at every multiply-add. -/
def all (b : Bool) : Choice := ⟨fun _ _ => b, fun _ => b, fun _ => b, fun _ => b, fun _ => b, fun _ => b⟩

/-- First and second step computed outright, with separate and with fused operations. -/
def Cert (p : Nat) : Prop := ∀ b : Bool,
  step p (all b) (start p fun _ => b) = target p ∧ step p (all b) (target p) = target p ∧
  0 < (curvature p (all b) (start p fun _ => b)).m ∧ 0 < (curvature p (all b) (target p)).m

theorem cert7 : Cert 7 := by unfold Cert; decide +kernel
theorem cert24 : Cert 24 := by unfold Cert; decide +kernel
theorem cert53 : Cert 53 := by unfold Cert; decide +kernel

/-! At p = 6 the second curvature is negative, for every choice of fusion.
    `dotAll` lists all values that some choice can produce. -/
def dotAll (p : Nat) : List Bin → Vec → Vec → List Bin
  | S, a::x, b::y => dotAll p (S.flatMap fun s =>
      if upd p false s a b = upd p true s a b then [upd p true s a b]
      else [upd p false s a b, upd p true s a b]) x y
  | S, _, _ => S

theorem dotFrom_mem (p : Nat) (c : Nat → Bool) : ∀ (i : Nat) (S : List Bin) (s : Bin) (x y : Vec),
    s ∈ S → dotFrom p c i s x y ∈ dotAll p S x y
  | i, S, s, [], y, h => by unfold dotFrom dotAll; exact h
  | i, S, s, _::_, [], h => by unfold dotFrom dotAll; exact h
  | i, S, s, a::x, b::y, h => by
    unfold dotFrom dotAll
    apply dotFrom_mem p c (i+1)
    rw [List.mem_flatMap]
    refine ⟨s, h, ?_⟩
    split
    · rename_i e; cases c i <;> simp [e]
    · cases c i <;> simp

theorem dot_mem (p : Nat) (c : Nat → Bool) (x y : Vec) : dot p c x y ∈ dotAll p [⟨0,0⟩] x y :=
  dotFrom_mem p c 0 _ _ x y (by simp)

theorem dot_only {p : Nat} {x y : Vec} {v : Bin} (h : ∀ w, w ∈ dotAll p [⟨0,0⟩] x y → w = v)
    (c : Nat → Bool) : dot p c x y = v := h _ (dot_mem p c x y)

def rowsAre (p : Nat) (h : Vec) : List Vec → Vec → Prop
  | r::A, v::q => (∀ w, w ∈ dotAll p [⟨0,0⟩] r h → w = v) ∧ rowsAre p h A q
  | [], [] => True
  | _, _ => False

def axpyIs (p : Nat) (a : Bin) : Vec → Vec → Vec → Prop
  | u::x, v::y, w::z => (∀ b : Bool, upd p b u a v = w) ∧ axpyIs p a x y z
  | [], [], [] => True
  | _, _, _ => False

instance rowsDec (p : Nat) (h : Vec) : ∀ A q, Decidable (rowsAre p h A q)
  | r::A, v::q => @instDecidableAnd _ _ inferInstance (rowsDec p h A q)
  | [], [] => .isTrue trivial
  | [], _::_ => .isFalse id
  | _::_, [] => .isFalse id

instance axpyDec (p : Nat) (a : Bin) : ∀ x y z, Decidable (axpyIs p a x y z)
  | u::x, v::y, w::z => @instDecidableAnd _ _ inferInstance (axpyDec p a x y z)
  | [], [], [] => .isTrue trivial
  | [], [], _::_ => .isFalse id
  | [], _::_, _ => .isFalse id
  | _::_, [], _ => .isFalse id
  | _::_, _::_, [] => .isFalse id

theorem mulVec_only {p : Nat} (c : Nat → Nat → Bool) {h : Vec} : ∀ (i : Nat) {A : List Vec} {q : Vec},
    rowsAre p h A q → mulVec p c i A h = q
  | i, [], [], _ => rfl
  | i, r::A, v::q, H => by unfold mulVec; rw [dot_only H.1, mulVec_only c (i+1) H.2]
  | i, [], _::_, H => H.elim
  | i, _::_, [], H => H.elim

theorem axpy_only {p : Nat} (c : Nat → Bool) {a : Bin} : ∀ (i : Nat) {x y z : Vec},
    axpyIs p a x y z → axpy p c i x a y = z
  | i, [], [], [], _ => rfl
  | i, u::x, v::y, w::z, H => by unfold axpy; rw [H.1, axpy_only c (i+1) H.2]
  | _, [], [], _::_, H => H.elim
  | _, [], _::_, _, H => H.elim
  | _, _::_, [], _, H => H.elim
  | _, _::_, _::_, [], H => H.elim

/-- A h in the first and in the second step at p = 6. -/
def q6 : Vec := [⟨42,-16⟩, ⟨0,0⟩, ⟨-42,-16⟩, ⟨32,-23⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩]
def q6' : Vec := [⟨-62,7⟩, ⟨0,0⟩, ⟨-36,3⟩, ⟨55,-5⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩]

theorem rho6 : ∀ w, w ∈ dotAll 6 [⟨0,0⟩] (rhs 6) (rhs 6) → w = num 6 8 := by decide +kernel
theorem rows6 : rowsAre 6 (rhs 6) (matrix 6) q6 := by decide +kernel
theorem rows6' : rowsAre 6 (target 6).h (matrix 6) q6' := by decide +kernel
theorem D6 : ∀ w, w ∈ dotAll 6 [⟨0,0⟩] (rhs 6) q6 → w = ⟨32,-23⟩ := by decide +kernel
theorem alpha6 : div 6 (num 6 8) ⟨32,-23⟩ = ⟨32,16⟩ := by decide +kernel
theorem x6 : axpyIs 6 ⟨32,16⟩ (List.replicate 8 (num 6 0)) (rhs 6) (target 6).x := by decide +kernel
theorem r6 : axpyIs 6 (neg ⟨32,16⟩) (rhs 6) q6 (target 6).r := by decide +kernel
theorem n6 : ∀ w, w ∈ dotAll 6 [⟨0,0⟩] (target 6).r (target 6).r → w = (target 6).rho := by decide +kernel
theorem h6 : axpyIs 6 (div 6 (target 6).rho (num 6 8)) (target 6).r (rhs 6) (target 6).h := by decide +kernel
theorem D6' : ∀ w, w ∈ dotAll 6 [⟨0,0⟩] (target 6).h q6' → w.m < 0 := by decide +kernel

/-- At p = 6 the state after one step is still `target 6`, but the next curvature is negative. -/
theorem negative6 (c0 : Nat → Bool) (c : Nat → Choice) :
    run 6 c0 c 1 = target 6 ∧ (curvature 6 (c 1) (run 6 c0 c 1)).m < 0 := by
  have e0 : run 6 c0 c 0 = ⟨List.replicate 8 (num 6 0), rhs 6, rhs 6, num 6 8⟩ := by
    show start 6 c0 = _
    unfold start
    rw [dot_only rho6]
  have e1 : run 6 c0 c 1 = target 6 := by
    show step 6 (c 0) (run 6 c0 c 0) = _
    rw [e0]
    have q : prod 6 (c 0) ⟨List.replicate 8 (num 6 0), rhs 6, rhs 6, num 6 8⟩ = q6 := mulVec_only _ 0 rows6
    have D : curvature 6 (c 0) ⟨List.replicate 8 (num 6 0), rhs 6, rhs 6, num 6 8⟩ = ⟨32,-23⟩ := by
      unfold curvature
      rw [q]
      exact dot_only D6 _
    unfold step
    simp only
    rw [D, q, alpha6, axpy_only (c 0).x 0 x6, axpy_only (c 0).r 0 r6, dot_only n6, axpy_only (c 0).h 0 h6]
  refine ⟨e1, ?_⟩
  rw [e1]
  have q : prod 6 (c 1) (target 6) = q6' := mulVec_only _ 0 rows6'
  unfold curvature
  rw [q]
  exact D6' _ (dot_mem _ _ _ _)

/-! Summary for the reader: what the stored data are, and the main theorem. -/
theorem precision (p : Nat) (hp : 7 ≤ p) : (2:Int)^p = 128 * 2^(p-7) ∧ (1:Int) ≤ 2^(p-7) := by
  have : p = 7 + (p-7) := by omega
  refine ⟨?_, itwo_pos _⟩
  conv => lhs; rw [this, ipow_add]
  rfl

/-- All entries of the stored matrix are exact: A = matz (128 t²) (5t+16) / (128 t²). -/
theorem matrix_values (p : Nat) (hp : 7 ≤ p) :
    VM ((2*p+7 : Nat) : Int) (matrix p) (matz (128*(2^p*2^p)) (5*2^p+16)) :=
  V_matrix (by omega) rfl (precision p hp).1 (precision p hp).2

theorem symmetric (S E : Int) : ∀ j, j < 8 →
    (matz S E).map (fun r => r.getD j 0) = (matz S E).getD j []
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

/-- The state at the start has exactly the values x = 0, r = h = b = (1,...,1), rho = 8. -/
theorem start_values (p : Nat) (hp : 7 ≤ p) (c0 : Nat → Bool) :
    VL 0 (start p c0).x (rep8 0) ∧ VL 0 (start p c0).r (rep8 1) ∧
    VL 0 (start p c0).h (rep8 1) ∧ V 0 (start p c0).rho 8 :=
  V_start (by omega) rfl (precision p hp).1 (precision p hp).2 c0

/-- The frozen state has exactly the values x = 512 t² b, r = (-R,1,R,-7,1,1,1,1),
    h = P b, rho = 8 P with R = 20t+64, P = 100t²+640t, t = 2^p. -/
theorem target_values (p : Nat) (hp : 7 ≤ p) :
    VL 0 (target p).x (rep8 (512*(2^p*2^p))) ∧
    VL 0 (target p).r [-(20*2^p+64), 1, 20*2^p+64, -7, 1, 1, 1, 1] ∧
    VL 0 (target p).h (rep8 (100*(2^p*2^p)+640*2^p)) ∧
    V 0 (target p).rho (8*(100*(2^p*2^p)+640*2^p)) :=
  have h := V_target (p := p) (by omega) rfl (precision p hp).1 (precision p hp).2
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

#print axioms matrix_values
#print axioms symmetric
#print axioms positive_definite
#print axioms square_completion
#print axioms true_residual
#print axioms start_values
#print axioms target_values
#print axioms rn_canon
#print axioms rn_nearest
#print axioms ties
#print axioms cert7
#print axioms cert24
#print axioms cert53
#print axioms negative6
#print axioms frozen

end FixedCG
