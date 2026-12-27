import Formal.ClockLampOrbitTag

/-!
Insert any five unit phases modulo a common rotation. A
second angle varies the remaining band correlations without
changing the relative phases on the five-dimensional block.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate

def center (z : Fin 5 → ℂ) := (∑ i, (z i).arg)/5
def offset (z : Fin 5 → ℂ) := patch (fun i => (z i).arg - center z)
def angles (z : Fin 5 → ℂ) (t : ℝ) (i : Fin 28) := offset z i + tag i*t

theorem compatible {a : ℝ} (b : a ≠ 0) (z : Fin 5 → ℂ) (t : ℝ) :
    Compatible (fun i => -(a*levels i)) (angles z t) := by
  intro n d
  have h : ∑ i, (n i:ℝ)*levels i = 0 := by
    apply mul_left_cancel₀ b
    simp only [mul_neg,sum_neg_distrib,neg_eq_zero] at d
    rw [mul_zero,mul_sum]
    simpa only [mul_left_comm a] using d
  have c : ∑ i, ((z i).arg - center z) = 0 := by
    simp [sum_sub_distrib,center]
    ring
  simp only [angles,offset,mul_add,sum_add_distrib,allowed _ c n h,← mul_assoc,
    ← sum_mul,fits n h,zero_mul,zero_add]

theorem unit (z : ℂ) (d : Complex.normSq z = 1) : rotation z.arg 1 = z := by
  have h : ‖z‖ = 1 := by simp [Complex.norm_def,d]
  simpa [rotation,h] using Complex.norm_mul_exp_arg_mul_I z

theorem active (z : Fin 5 → ℂ) (d : ∀ i, Complex.normSq (z i) = 1) (k : Fin 5) :
    rotation (offset z (idx2 k)) 1 = z k * rotation (-center z) 1 := by
  rw [offset,at_band,sub_eq_add_neg,Density.add,unit _ (d k)]

theorem by_tag (z : Fin 5 → ℂ) (t : ℝ) (i : Fin 28) :
    rotation (angles z t i) 1 = rotation (offset z i) 1 * rotation (tag i) t := by
  rw [angles,Density.add]
  simp [rotation]

end ClockNetwork.LampOrbit
