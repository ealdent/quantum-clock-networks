import TorusShellSlice
import TorusOsgoodParts

/-! # Gaussian integration by parts with unrestricted spectator dependence -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc neutral ket law matrix coeff)
open Osgood (axis Line CF score)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000


open AntiWick.Infinite (joint plane coordinate law_integral)
open AntiWick.Infinite.Shell (resample)
open Osgood (integral_density joint_line)

/-- Unlike an assumption of global differentiability, one directional derivative
suffices and we only need integrability in the full law. -/
private theorem in_slot (a : ℂ) {f g : CF Unit}
    (h : Line (axis () a) f g) (hf : Integrable f (law Unit))
    (hg : Integrable g (law Unit))
    (hs : Integrable (fun z => score () a z * f z) (law Unit)) :
    (∫ z, g z ∂law Unit) = ∫ z, score () a z * f z ∂law Unit := by
  have ni : Integrable (fun z => -((joint z:ℂ) * score () a z) * f z) volume := by
    simpa only [neg_mul,mul_assoc] using (integral_density hs).neg
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=ContinuousLinearMap.mul ℝ ℂ) (μ:=volume) (v:=axis () a)
    (f:=fun z => (joint z:ℂ)) (f':=fun z => -((joint z:ℂ) * score () a z))
    (g:=f) (g':=g) ni (integral_density hg) (integral_density hf)
    (joint_line () a) h
  rw [law_integral,law_integral]
  change (∫ z, (joint z:ℂ) * g z) =
    - ∫ z, -((joint z:ℂ) * score () a z) * f z at e
  simpa only [neg_mul,mul_assoc,integral_neg,neg_neg] using e

variable {κ : Type} [DecidableEq κ]

private def replaceSlot (i : κ) (p : (κ → ℂ) × (Unit → ℂ)) := Function.update p.1 i (p.2 ())

private theorem replaceSlot_law (i : κ) :
    MeasurePreserving (replaceSlot i) ((law κ).prod (law Unit)) (law κ) := by
  have h : MeasurePreserving (fun z : Unit → ℂ => z ()) (law Unit) plane :=
    ⟨measurable_pi_apply (),coordinate ()⟩
  exact (resample i).comp ((MeasurePreserving.id _).prod h)

private theorem replaceSlot_integral (i : κ) {f : CF κ} (hf : Integrable f (law κ)) :
    (∫ z, f z ∂law κ) =
      ∫ z, (∫ w, f (replaceSlot i (z,w)) ∂law Unit) ∂law κ := by
  have h := integral_map (replaceSlot_law i).measurable.aemeasurable
    (show AEStronglyMeasurable f _ from (replaceSlot_law i).map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [(replaceSlot_law i).map_eq] at h
  exact h.trans (integral_prod _ ((replaceSlot_law i).integrable_comp_of_integrable hf))

private theorem replaceSlot_axis (i : κ) (a : ℂ) (z : κ → ℂ) (w : Unit → ℂ) (t : ℝ) :
    replaceSlot i (z,w + t • axis () a) = replaceSlot i (z,w) + t • axis i a := by
  funext l
  by_cases he : l = i
  · subst l
    simp [replaceSlot,axis]
  simp [replaceSlot,axis,he]

private theorem replaceSlot_score (i : κ) (a : ℂ) (z : κ → ℂ) (w : Unit → ℂ) :
    score i a (replaceSlot i (z,w)) = score () a w := by simp [score,replaceSlot]

/-- Single-coordinate integration by parts for the full product Gaussian.
There is no finiteness or cutoff assumption on the spectator modes. -/
theorem gaussian_slot (i : κ) (a : ℂ) {f g : CF κ}
    (h : Line (axis i a) f g) (hf : Integrable f (law κ))
    (hg : Integrable g (law κ)) (hs : Integrable (fun z => score i a z * f z) (law κ)) :
    (∫ z, g z ∂law κ) = ∫ z, score i a z * f z ∂law κ := by
  rw [replaceSlot_integral i hg,replaceSlot_integral i hs]
  refine integral_congr_ae ?_
  filter_upwards [((replaceSlot_law i).integrable_comp_of_integrable hf).prod_right_ae,
    ((replaceSlot_law i).integrable_comp_of_integrable hg).prod_right_ae,
    ((replaceSlot_law i).integrable_comp_of_integrable hs).prod_right_ae] with z h₀ h₁ h₂
  change Integrable (fun w => score i a (replaceSlot i (z,w)) * f (replaceSlot i (z,w)))
    (law Unit) at h₂
  simp_rw [replaceSlot_score] at h₂ ⊢
  refine in_slot a (f:=fun w => f (replaceSlot i (z,w))) ?_ h₀ h₁ h₂
  intro w
  simp_rw [replaceSlot_axis]
  exact h _

#print axioms gaussian_slot
end ADM.Quantum.Sharp.Free
