import TensorCubicSign

/-! # Uniform bounds for the frequency polynomial and its fluctuation factor -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

open Wick
open scoped ComplexConjugate

theorem mark_abs (j : Bool) {a : ℝ} (ha : 0 < a) : |mark j a| = a := by
  cases j <;> simp [mark,abs_of_pos ha]

theorem mark_loss (j : Bool) (a : ℝ) : a = mark j a + 2*(if j then 0 else a) := by
  cases j <;> simp [mark]
  ring

theorem Bump.marked (h : Bump s t f) (hc : c ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Triad) (j : Signs) (M : ℝ), 0 ≤ M → loss g j ≤ M →
      let x := mark j.1 (siteK g.a)
      let y := mark j.2.1 (siteK g.b)
      let z := mark j.2.2 (siteK g.d)
      ‖mix s t c f (x+y+z) (x*y+y*z+z*x) (x*y*z)‖ * (Burst.sumK g)^m ≤
        C * (2+4*M)^(m+3) := by
  obtain ⟨C,hC,b⟩ := h.powers hc m
  refine ⟨C,hC,fun g j M hM hl => ?_⟩
  dsimp only
  apply b _ _ _ _ _ (Burst.sumK_pos g).le hM
  · unfold Burst.sumK
    unfold Wick.loss at hl
    linarith [mark_loss j.1 (siteK g.a),mark_loss j.2.1 (siteK g.b),mark_loss j.2.2 (siteK g.d)]
  · apply le_trans ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
    simp only [mark_abs _ (siteK_pos _),Burst.sumK,le_refl]
  · apply le_trans ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
    simp only [abs_mul,mark_abs _ (siteK_pos _)]
    exact (le_abs_self (frequencies g).pairs).trans (pairs_bound _)
  · simp only [abs_mul,mark_abs _ (siteK_pos _)]
    exact (le_abs_self (frequencies g).prod).trans (prod_bound _)

def signedM (c : ℝ) (g : Triad) (j : Signs) :=
  Wick.signed j.1 (channel c (siteK g.a)) * Wick.signed j.2.1 (channel c (siteK g.b)) *
    Wick.signed j.2.2 (channel c (siteK g.d)) * (4 * Triad.factor)

theorem signedM_norm (c : ℝ) (g : Triad) (j : Signs) :
    ‖signedM c g j‖ = ‖multiplier c (frequencies g)‖ := by
  have e (b : Bool) (z : ℂ) : ‖Wick.signed b z‖ = ‖z‖ := by cases b <;> simp [Wick.signed]
  simp only [signedM,multiplier,norm_mul,e,frequencies]

#print axioms Bump.marked
#print axioms signedM_norm

end Window

end ADM.Quantum.HJ.TensorCubic
