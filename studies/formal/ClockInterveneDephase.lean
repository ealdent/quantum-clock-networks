import Formal.ClockInterveneLeakage

/-! Pinching inequality for a bypass with finitely many distinguishable labels. The Gram factor is the incidence matrix of the complete graph. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {L : Type} [Fintype L]
def centered (x y : L) : ℂ := (Fintype.card L : ℂ) * diagOne x y - 1

theorem gram_centered : Positive (centered (L := L)) := by
  have d : Positive (fun x y : L => 2 * centered x y) := by
    refine ⟨L × L,inferInstance,fun x e => diagOne x e.1 - diagOne x e.2,?_⟩
    intro x y
    rw [Fintype.sum_prod_type]
    have u (i j : L) : conj (diagOne i j) = diagOne i j := by simp [diagOne]
    simp only [map_sub,u,sub_mul,mul_sub,sum_sub_distrib]
    by_cases h : x = y
    · subst y
      simp [diagOne,centered]
      ring
    simp [diagOne,centered,h]
    ring
  convert half_pos d using 1
  funext i j
  ring

theorem pinch_positive (label : B → L) {F : Table (A × B)} (p : Positive F) :
    Positive (fun x y => (Fintype.card L : ℂ) * sealed label F x y - F x y) := by
  convert times_pos (lift_pos gram_centered (fun x : A × B => label x.2)) p using 1
  funext x y
  by_cases h : label x.2 = label y.2 <;> simp [centered,diagOne,sealed,h]
  ring

variable [Fintype A] [Fintype B]
theorem pinch (label : B → L) {r F : Table (A × B)} (s : State r) (p : Positive F) :
    (weight r F).re ≤ (Fintype.card L : ℝ) * (weight (sealed label r) F).re := by
  have a := positive_trace s (pinch_positive label p)
  have e : weight r (fun x y => (Fintype.card L : ℂ) * sealed label F x y - F x y) =
      (Fintype.card L : ℂ) * weight (sealed label r) F - weight r F := by
    simp only [weight,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : label i.2 = label j.2 <;> simp [sealed,h,Ne.symm]
    ring
  rw [e,sub_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero] at a
  exact sub_nonneg.mp a
end Decision

end ClockNetwork.Intervene.Visibility
