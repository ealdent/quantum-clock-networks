import AffineJet

/-! # A local frame change gains k spatial derivatives at order 2k -/
noncomputable section
namespace ADM.AffineJet
open Polynomial Finset
set_option maxHeartbeats 800000

variable {R : Type*} [Ring R] {n k : ℕ} {A B U V : R[X]}

theorem Same.left_drop (h : Same k A B) (e : Same k U V) (hn : n ≤ 2*k+1) :
    ((A-B)*U).coeff n = ((A-B)*V).coeff n := by
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have t := Finset.mem_antidiagonal.mp hx
  by_cases a : x.1 ≤ k
  · rw [coeff_sub,h _ a,sub_self,zero_mul,zero_mul]
  · rw [e x.2 (by omega)]

def coordinate (k n : ℕ) (A U : R[X]) : R := (cut k U * A).coeff n

/-- U is the inverse jet of A. V is the inverse jet of the transformed frame B A. -/
theorem cancel (a : Inverts k A U) (b : Inverts k (B*A) V) :
    Same k (cut k V * B) (cut k U) := by
  have e : Same k (V*B*A) 1 := by rw [mul_assoc]; exact b.left
  exact ((cut_same _ _).mul (Same.refl k B)).trans
    ((e.inverse a.right).trans (cut_same _ _).symm)

theorem gain (a : Inverts k A U) (b : Inverts k (B*A) V) (hn : n ≤ 2*k+1) :
    coordinate k n (B*A) V - coordinate k n A U =
      ((cut k V * B - cut k U) * cut k A).coeff n := by
  rw [coordinate,coordinate,← coeff_sub,← mul_assoc,← sub_mul]
  exact (cancel a b).left_drop (cut_same _ _).symm hn

theorem lower_inverse {A' U' : R[X]} (a : Inverts k A U) (a' : Inverts k A' U')
    (e : Same k A A') : cut k U = cut k U' := by
  have h := (e.mul (Same.refl k U')).trans a'.right
  exact (a.left.inverse h).cut_eq

/-- No derivative above k of the fluctuating frame enters the correction. -/
theorem gain_low {A' U' V' : R[X]}
    (a : Inverts k A U) (b : Inverts k (B*A) V)
    (a' : Inverts k A' U') (b' : Inverts k (B*A') V')
    (e : Same k A A') (hn : n ≤ 2*k+1) :
    coordinate k n (B*A) V - coordinate k n A U =
      coordinate k n (B*A') V' - coordinate k n A' U' := by
  rw [gain a b hn,gain a' b' hn,e.cut_eq,lower_inverse a a' e,
    lower_inverse b b' ((Same.refl _ _).mul e)]

#print axioms Same.left_drop
#print axioms cancel
#print axioms gain
#print axioms lower_inverse
#print axioms gain_low
end ADM.AffineJet
