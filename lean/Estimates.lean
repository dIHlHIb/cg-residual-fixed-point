import Positive

/-! Exact certificates for the size estimates. Author dIHlHIb.
AI-assisted work without human review. -/
namespace FixedCG
open RelRoots (Real)
set_option maxHeartbeats 1000000

/-- The scaled integer matrix representing the stored bits, its real
quadratic form and the full iteration result, with the same parameters. -/
theorem real_system (p : Nat) (hp : 7 ≤ p) (c0 : Nat → Bool) (c : Nat → Choice) (n : Nat) :
    let t := (2 : Int)^p
    let S := 128*(t*t)
    let E := 5*t+16
    (2 : Int)^(2*p+7) = S ∧
    VM ((2*p+7 : Nat) : Int) (matrix p) (matz S E) ∧
    (∀ j, j < 8 → (matz S E).map (fun r => r.getD j 0) = (matz S E).getD j []) ∧
    (∀ a b c d e f g h : Real,
      ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0) →
      0 < quadratic S E [a,b,c,d,e,f,g,h]) ∧
    run p c0 c (n+1) = target p ∧
    0 < (run p c0 c n).rho.m ∧ 0 < (curvature p (c n) (run p c0 c n)).m := by
  refine ⟨?_,matrix_values p hp,symmetric _ _,real_positive_definite p hp,frozen p hp c0 c n⟩
  rw [show 2*p+7 = 7+(p+p) by omega, ipow_add,ipow_add]
  rfl

def norm2 (v : List Int) := sdot v v
def storedR (r : Int) := [-r,1,r,-7,1,1,1,1]
def trueR (r : Int) := [1-r,1,1+r,-7,1,1,1,-7]

theorem residual_size (p : Nat) (hp : 7 ≤ p) (c0 : Nat → Bool)
    (c : Nat → Choice) (n : Nat) :
    let t := (2 : Int)^p
    let S := 128*(t*t)
    let r := 20*t+64
    VL 0 (run p c0 c (n+1)).r (storedR r) ∧
    VL 0 (run p c0 c (n+1)).x (rep8 (512*(t*t))) ∧
    (apply (matz S (5*t+16)) (rep8 (512*(t*t)))).map (fun a => S*1-a) =
      (trueR r).map (fun x => S*x) ∧
    norm2 (storedR r) = 2*(r*r)+54 ∧ norm2 (trueR r) = 2*(r*r)+104 ∧
    4 * norm2 (storedR r) ≥ (r*r)*norm2 (rep8 1) ∧
    4 * norm2 (trueR r) ≥ (r*r)*norm2 (rep8 1) := by
  rw [(frozen p hp c0 c n).1]
  refine ⟨(target_values p hp).2.1,(target_values p hp).1,true_residual _ _ rfl,?_,?_,?_,?_⟩ <;>
    (generalize 20*(2:Int)^p+64 = r; simp only [storedR,trueR,rep8,norm2,sdot]; poly)

/-- Denominator-cleared, squared backward-error bound. Replacing
‖A‖‖x‖+‖b‖ by 3‖x‖ only makes the estimated error larger. -/
theorem backward_certificate (p : Nat) (hp : 7 ≤ p) :
    let t := (2 : Int)^p
    let r := 20*t+64
    let X := rep8 (512*(t*t))
    norm2 (trueR r) * ((3072*t*t)*(3072*t*t)) ≤
      ((r+1)*(r+1)) * (9*norm2 X) ∧ (r+1)*(140*t) < 3072*t*t := by
  have h := (scales p hp).1
  generalize (2 : Int)^p = t at *
  have ht : 0 ≤ t := by omega
  have tt := Int.mul_le_mul_of_nonneg_right h ht
  dsimp only
  constructor
  · have z : 4 * norm2 (trueR (20*t+64)) ≤ 8*((20*t+64+1)*(20*t+64+1)) := by
      simp only [norm2,trueR,sdot]
      poly
    have q := Int.mul_le_mul_of_nonneg_right z (sq_nonneg (1536*t*t))
    generalize norm2 (trueR (20*t+64)) = b at q ⊢
    generalize (20*t+64+1)*(20*t+64+1) = a at q ⊢
    have rep (z : Int) : norm2 (rep8 z) = 8*(z*z) := by
      simp only [norm2,rep8,sdot]
      poly
    rw [rep]
    poly at *
  · poly

/-- Two Rayleigh quotients in the common integer scale S. Their ratio
is 768 t². The interpretation via the spectral theorem is separate. -/
theorem rayleigh (t : Int) :
    let S := 128*(t*t)
    let A := matz S (5*t+16)
    let e : List Int := [1,0,0,0,0,0,0,0]
    let b := rep8 1
    sdot e (apply A e) = 3*S ∧ norm2 e = 1 ∧
    sdot b (apply A b) = 4 ∧ norm2 b = 8 ∧
    sdot e (apply A e) * norm2 b =
      768*(t*t) * (sdot b (apply A b) * norm2 e) := by
  simp only [apply,matz,rep8,norm2,List.map,sdot,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add]
  exact ⟨by poly,rfl,by poly,rfl,by poly⟩

#print axioms real_system
#print axioms residual_size
#print axioms backward_certificate
#print axioms rayleigh
end FixedCG
