import Fixed
import RelRoots.Reals

/-! Real positive definiteness using the exact stored coefficients.
Author dIHlHIb. AI-assisted, without human review. -/
namespace FixedCG
open RelRoots CRing OField
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def dotR : List Real → List Real → Real
  | a::x, b::y => a*b + dotR x y
  | _, _ => 0

/-- Quadratic form of the matrix of integer numerators. -/
def numerator (S E : Int) (z : List Real) : Real :=
  dotR z ((matz S E).map fun row => dotR (row.map ic) z)

/-- Quadratic form after division by the common denominator. -/
def quadratic (S E : Int) (z : List Real) : Real := Fld.inv (ic S) * numerator S E z

theorem completion_real (S E : Int) (a b c d e f g h : Real) :
    let s : Real := ic S
    let u : Real := ic E
    let sq := fun x : Real => x*x
    s * numerator S E [a,b,c,d,e,f,g,h] =
      sq (s*(b-a)) + sq (s*(b-a)) + sq (s*(a-c)+u*h) + sq (s*(c-d)) +
      sq (s*(d-e)+ic 2*h) + sq (s*(e-f)+ic 2*h) +
      sq (s*(f-g)+ic 2*h) + sq (s*(g-h)+ic 2*h) + ic (4*S-E*E-16) * sq h := by
  simp only [numerator,matz,List.map,dotR,ic_mul,ic_sub,ic_neg,ic_zero,zero_mul,zero_add]
  cring

private theorem split_sum {x y : Real} (nx : 0 ≤ x) (ny : 0 ≤ y) (h : x+y ≤ 0) :
    x ≤ 0 ∧ y ≤ 0 := by
  constructor
  · exact le_trans _ _ _ (le_of ny (by cring)) h
  · exact le_trans _ _ _ (le_of nx (by cring)) h

private theorem vanish {x : Real} (le : x*x ≤ 0) : x = 0 := by
  have eq := le_antisymm _ _ le (mul_self_nonneg x)
  exact (Fld.mul_eq_zero eq).elim id id

private theorem propagate {s x y : Real} (hs : 0 < s) (w : s * (x-y) = 0) :
    x = y := by
  have h := (Fld.mul_eq_zero w).resolve_left (ne_of_gt hs)
  exact le_antisymm _ _ (le_of (le_refl 0) (by rw [show y-x = -(x-y) by cring,h,neg_zero]))
    (le_of (le_refl 0) h)

private theorem ic_pos {x : Int} (hx : 0 < x) : (0 : Real) < ic x := by
  cases x with
  | ofNat n => change 0 < (n : Int) at hx; exact nc_pos (by omega : 0 < n)
  | negSucc n => omega

theorem scales (p : Nat) (hp : 7 ≤ p) :
    let t := (2 : Int)^p
    let S := 128*(t*t)
    let E := 5*t+16
    128 ≤ t ∧ 0 < S ∧ 0 < 4*S-E*E-16 := by
  dsimp only
  have h := precision p hp
  have l : 128 ≤ (2 : Int)^p := by omega
  have k := Int.mul_le_mul_of_nonneg_right l (by omega : 0 ≤ (2 : Int)^p)
  refine ⟨l,by omega,?_⟩
  poly

theorem real_positive_definite (p : Nat) (hp : 7 ≤ p) (a b c d e f g h : Real)
    (ne : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0)) :
    0 < quadratic (128*(2^p*2^p)) (5*2^p+16) [a,b,c,d,e,f,g,h] := by
  let S := (128*(2^p*2^p) : Int)
  let E := (5*2^p+16 : Int)
  have hs : (0 : Real) < ic S := ic_pos (scales p hp).2.1
  have hc : (0 : Real) < ic (4*S-E*E-16) := ic_pos (scales p hp).2.2
  apply mul_pos (inv_pos hs)
  intro bad
  have contra := mul_le_mul_left (le_of_lt hs) bad
  rw [mul_zero,completion_real S E] at contra
  dsimp only at contra
  have t := fun x : Real => mul_self_nonneg x
  have n := t (ic S*(b-a))
  have n1 := add_nonneg n n
  have n2 := add_nonneg n1 (t (ic S*(a-c)+ic E*h))
  have n3 := add_nonneg n2 (t (ic S*(c-d)))
  have n4 := add_nonneg n3 (t (ic S*(d-e)+ic 2*h))
  have n5 := add_nonneg n4 (t (ic S*(e-f)+ic 2*h))
  have n6 := add_nonneg n5 (t (ic S*(f-g)+ic 2*h))
  have n7 := add_nonneg n6 (t (ic S*(g-h)+ic 2*h))
  obtain ⟨le,z⟩ := split_sum n7 (mul_nonneg _ _ (le_of_lt hc) (t h)) contra
  have hz : h = 0 := vanish (not_lt.mp fun gt => mul_pos hc gt z)
  obtain ⟨le,z7⟩ := split_sum n6 (t _) le
  obtain ⟨le,z6⟩ := split_sum n5 (t _) le
  obtain ⟨le,z5⟩ := split_sum n4 (t _) le
  obtain ⟨le,z4⟩ := split_sum n3 (t _) le
  obtain ⟨le,z3⟩ := split_sum n2 (t _) le
  obtain ⟨le,z2⟩ := split_sum n1 (t _) le
  have z1 := (split_sum n n le).1
  apply ne
  subst h
  simp only [mul_zero,add_zero] at z7 z6 z5 z4 z2
  have gg := propagate hs (vanish z7)
  have ff := (propagate hs (vanish z6)).trans gg
  have ee := (propagate hs (vanish z5)).trans ff
  have dd := (propagate hs (vanish z4)).trans ee
  have cc := (propagate hs (vanish z3)).trans dd
  have aa := (propagate hs (vanish z2)).trans cc
  exact ⟨aa,(propagate hs (vanish z1)).trans aa,cc,dd,ee,ff,gg,rfl⟩

#print axioms RelRoots.Real.complete
#print axioms completion_real
#print axioms real_positive_definite
end
end FixedCG
