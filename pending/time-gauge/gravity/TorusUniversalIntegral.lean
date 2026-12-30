import TorusUniversalAverage

/-! # Exact centering in the imaginary quadrature with infinitely many spectators -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Universal
open TorusSpace Wheeler Filter Set
open AntiWick.Infinite (AllMode law)
open scoped InnerProductSpace
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open MeasureTheory
open AntiWick.Infinite.Quadrature (Y setY mirror scaleTest scaleTest_measurable scaleTest_zero
  scaleTest_bounded_mul measurable_Y measurable_setY mirror_law centered interval)

variable (i : AllMode) (r : ℝ) (f : Labels → ℝ)

/-- Subtract the even pair at the fixed reference quadrature. -/
def contrast (i : AllMode) (r : ℝ) (f : Labels → ℝ) (z : Labels) :=
  weight r (Y i z) * (f z + f (mirror i z) -
    (f (setY i z (Real.sqrt r)) + f (setY i z (-Real.sqrt r))))

theorem mean_contrast {C : ℝ} (hf : Measurable f) (hb : ∀ z, |f z| ≤ C) :
    Integrable (contrast i r f) (law AllMode) ∧
    (∫ z, contrast i r f z ∂law AllMode) = 2 * ∫ z, avgWeight i r f z ∂law AllMode := by
  have f0 : Integrable (avgWeight i r f) (law AllMode) := scaleTest_bounded_mul _ _ _ hf hb
  have f1 : Integrable (avgWeight i r (fun z => f (mirror i z))) (law AllMode) :=
    scaleTest_bounded_mul _ _ _ (hf.comp (mirror_law i).measurable) (fun _ => hb _)
  have ft (t : ℝ) : Integrable (avgWeight i r (fun z => f (setY i z t))) (law AllMode) :=
    scaleTest_bounded_mul _ _ _ (hf.comp (measurable_setY i t)) (fun _ => hb _)
  have h : contrast i r f = (avgWeight i r f + avgWeight i r (fun z => f (mirror i z))) -
      (avgWeight i r (fun z => f (setY i z (Real.sqrt r))) +
       avgWeight i r (fun z => f (setY i z (-Real.sqrt r)))) := by
    funext z
    simp only [contrast,avgWeight,Pi.sub_apply,Pi.add_apply,mul_sub,mul_add]
  rw [h]
  refine ⟨(f0.add f1).sub ((ft _).add (ft _)),?_⟩
  rw [integral_sub' (f0.add f1) ((ft _).add (ft _)),integral_add' f0 f1,
    integral_add' (ft _) (ft _),reflect i r hf,at_constant i r hf,at_constant i r hf]
  ring

#print axioms mean_contrast

end ADM.Quantum.TorusAtlas.Clip.Universal
