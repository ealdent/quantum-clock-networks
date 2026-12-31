import SliceAccuracyRestrictBase
import SliceConePositive

/-! # Finite coefficient tests on arbitrary Hilbert fibers -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}

/-- Ordered products live in a finite coefficient space even for an
infinite-dimensional fiber. -/
abbrev Row (ι : Type) := ι × ι → ℝ

def action (P : ι → Op E) : Row ι →ₗ[ℝ] Op E where
  toFun f := ∑ i, ∑ j, (f (i,j) : ℂ) • (P i * P j)
  map_add' f g := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,Complex.coe_smul,smul_smul,smul_eq_mul]

open Classical in
def pick (i j : ι) : Row ι := fun x => if x = (i,j) then 1 else 0

theorem action_pick (P : ι → Op E) (i j : ι) :
    action P (pick i j) = P i * P j := by
  classical
  change (∑ k, ∑ m, ((pick i j (k,m)) : ℂ) • (P k * P m)) = _
  rw [Finset.sum_eq_single i]
  · simp [pick]
  · intro k _ hk
    simp [pick,hk]
  · simp

def coeff (S : Finset ι) (u v w : ι → ℝ) : Row ι :=
  fun p => masked S u p.1 * masked S v p.2 - masked S w p.2

theorem action_err (ht : ∑ i, P i = 1) (S : Finset ι) (u v w : ι → ℝ) :
    action P (coeff S u v w) = err S P u v w := by
  rw [err,← weighted_masked,← weighted_masked S P v,← weighted_masked S P w]
  rw [show weighted Finset.univ P (masked S w) =
    (∑ i, P i) * weighted Finset.univ P (masked S w) by rw [ht,one_mul]]
  change (∑ i, ∑ j, ((coeff S u v w (i,j)) : ℂ) • (P i * P j)) = _
  simp only [weighted,Finset.sum_mul]
  simp only [coeff,Finset.mul_sum,Complex.ofReal_sub,
    Complex.ofReal_mul,sub_smul,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.sum_sub_distrib,mul_comm (_ : ℂ)]

/-- A single arbitrary measurement. Bounds quantified over this structure
are independent of the dimension of the complex Hilbert space. -/
structure Device (ι : Type) [Fintype ι] where
  H : Type
  [norm : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  effect : ι → Op H
  self : ∀ i, IsSelfAdjoint (effect i)
  pos : ∀ i x, 0 ≤ (⟪x,effect i x⟫_ℂ).re
  total : ∑ i, effect i = 1

attribute [instance] Device.norm Device.inner Device.complete
#print axioms action_pick
#print axioms action_err

end Accuracy

end ADM.Slice
