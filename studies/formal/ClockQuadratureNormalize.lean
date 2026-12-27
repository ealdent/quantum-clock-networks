import Formal.ClockQuadratureFactor

/-!
Turn an unnormalized sum of product rays into the same
kind of hidden product lottery used by the leakage bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}

theorem normalized (i : X × Y) {v : X × Y → ℂ} (e : Line v) :
    ∃ a b, weight a = 1 ∧ weight b = 1 ∧
      ray v = weight v • ray (Apparatus.product a b) := by
  rcases (weight_nn v).eq_or_lt with h|h
  · refine ⟨Meter.ket i.1,Meter.ket i.2,dirac _,dirac _,?_⟩
    rw [← h,zero_smul,(weight_zero v).mp h.symm]
    ext j k
    simp [ray,Matrix.vecMulVec_apply]
  obtain ⟨a,b,rfl⟩ := product e
  rw [mass_product] at h
  have x := pos_of_mul_pos_left h (weight_nn b)
  have y := pos_of_mul_pos_right h (weight_nn a)
  refine ⟨Challenge.unit a,Challenge.unit b,Challenge.unit_weight _ x,
    Challenge.unit_weight _ y,?_⟩
  have f : Apparatus.product (Challenge.unit a) (Challenge.unit b) =
      (Challenge.amplitude a * Challenge.amplitude b) • Apparatus.product a b := by
    funext j
    simp only [Challenge.unit,Apparatus.product,Pi.smul_apply,smul_eq_mul]
    ring
  rw [f,scaled,map_mul,Challenge.amplitude_sq,Challenge.amplitude_sq,← mul_inv,
    mass_product,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem separable {v : I → X × Y → ℂ} (h : State ρ) (e : ρ = ∑ k, ray (v k))
    (l : ∀ k, Line (v k)) : EnergyShell.Separable ρ := by
  have g := h.normalized
  have b : Nonempty (X × Y) := by
    by_contra c
    letI := not_nonempty_iff.mp c
    simp [Matrix.trace] at g
  choose a f p q w using fun k => normalized (Classical.choice b) (l k)
  refine ⟨I,inferInstance,fun k => weight (v k),a,f,fun _ => weight_nn _,?_,p,q,?_⟩
  · apply Complex.ofReal_injective
    rw [e,Matrix.trace_sum] at g
    simpa only [trace_ray,Complex.ofReal_sum,Complex.ofReal_one] using g
  rw [e]
  exact sum_congr rfl fun k _ => w k

end ClockNetwork.Quadrature
