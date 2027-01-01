import TorusMovingWidthBase
import TorusOrbitBoundTail

/-! # Infinite wave support with uniform analytic width -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas frame_read wave)
open LatticeAtlas (atom_pack envelope envelope_pos)
open LatticeLift (field_pair)
open TensorForm (Index)
open Osgood
open Real (exp)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε t : ℝ} {u : Atlas s c} {γ : ℝ → Input}


namespace Segment
variable (q : Segment u a T ε γ)
include q

/-- A single summable majorant on the full polarized lattice suffices.
No interchange of time differentiation and infinite sums is required. -/
theorem speed_of_majorant {g : Index → ℝ} (hg : Summable g)
    (h : ∀ t, |t| ≤ T → ∀ j, TensorForm.K j ^ 6 * storedRate (deriv γ t) j ≤ g j) :
    ∃ V, Speed u T γ V := by
  have hsum (k : Fin 2) : Summable (fun i : Site => g (idx i k)) :=
    hg.comp_injective (show Function.Injective (fun i : Site => idx i k) from
      fun _ _ he => congrArg LatticeAtlas.site he)
  let U (i : Site) := g (idx i 0) + g (idx i 1)
  have hu : Summable U := (hsum 0).add (hsum 1)
  apply q.speed_iff.mpr
  refine ⟨∑' i, U i,fun r hr => ?_⟩
  have hh (i : Site) : storedWeight (deriv γ r) i ≤ U i := by
    rw [storedWeight,mul_add]
    exact add_le_add (h r hr (idx i 0)) (h r hr (idx i 1))
  have hs : Summable (storedWeight (deriv γ r)) :=
    Summable.of_nonneg_of_le (fun i => by unfold storedWeight storedRate; positivity) hh hu
  exact ⟨_,hs.hasSum,hs.tsum_le_tsum hh hu⟩

/-- Ten powers of algebraic decay of the stored velocities leave four
summable powers after paying for the six powers in the speed estimate. -/
theorem speed_of_ten {C : ℝ}
    (h : ∀ t, |t| ≤ T → ∀ j, TensorForm.K j ^ 10 * storedRate (deriv γ t) j ≤ C) :
    ∃ V, Speed u T γ V := by
  apply q.speed_of_majorant (LatticeAtlas.reciprocal_sum.mul_left C)
  intro r hr j
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (LatticeAtlas.loss_pos j),LatticeAtlas.loss]
  exact le_trans (le_of_eq (by ring)) (h r hr j)

/-- Uniform analytic slack on both physical canonical velocities gives
finite speed, even for a reference with infinitely many nonzero modes. -/
theorem speed_of_width (h : ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t, |t| ≤ T → ∀ j : Index,
    |LatticeAtlas.coefficient (deriv γ t).2.1.2 j| +
      |LatticeAtlas.coefficient (deriv γ t).2.2.2 j| ≤
        C * envelope j * exp (-δ * TensorForm.K j)) : ∃ V, Speed u T γ V := by
  obtain ⟨C,hC,δ,hδ,hb⟩ := h
  apply q.speed_of_ten (C := C * ((Nat.factorial 10 : ℝ) / δ ^ 10))
  intro r hr j
  have h₁ := hb r hr j
  rw [LatticeAtlas.coefficient,LatticeAtlas.coefficient,abs_mul,abs_mul,
    abs_of_pos (envelope_pos j),← mul_add,neg_mul] at h₁
  have h₂ : storedRate (deriv γ r) j ≤ C * exp (-(δ * TensorForm.K j)) :=
    le_of_mul_le_mul_left (h₁.trans_eq (by ring)) (envelope_pos j)
  calc
    _ ≤ TensorForm.K j ^ 10 * (C * exp (-(δ * TensorForm.K j))) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = C * (TensorForm.K j ^ 10 * exp (-(δ * TensorForm.K j))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exponential_cost hδ 10 (TensorForm.K_pos j)) hC.le

#print axioms speed_of_majorant
#print axioms speed_of_ten
#print axioms speed_of_width

end Segment
end ADM.Quantum.Motion.Moving
