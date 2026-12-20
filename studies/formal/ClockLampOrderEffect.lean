import Formal.ClockLampOrderPattern

/-!
A uniform bound for every effect on the system. Centering
at half the identity avoids an extra factor of two.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrder
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame LampOrbit FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Stationary Selection Reservoir
variable {X : Type} [Fintype X] {K M : Operator X} {u v : X → ℂ} {ε a : ℝ}

theorem centered (f : Effect M) (h : weight u = 1) (x : X → ℂ)
    (e : 0 ≤ ε) (g : weight x ≤ ε^2) :
    |(dot x (M u-((1/2:ℝ):ℂ) • u)).re| ≤ ε/2 := by
  have j : weight (M u-((1/2:ℝ):ℂ) • u) ≤ 1/4 := by
    rw [Offset.shifted_weight M _ f.herm,h]
    have b := Apparatus.yes f u
    unfold mean at b
    linarith
  have k := (re_sq x _).trans (mul_le_mul g j (weight_nn _) (sq_nonneg ε))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith

theorem test (f : Effect M) (h : weight u = 1) (p : weight v = 1)
    (e : 0 ≤ ε) (g : weight (u-v) ≤ ε^2) :
    |mean M u - mean M v| ≤ ε := by
  have b := abs_le.mp (centered f h _ e g)
  have c := abs_le.mp (centered f p _ e g)
  have t : (dot v (M u)).re = (dot u (M v)).re := by
    rw [f.herm,← dual,Complex.conj_re]
  have w : (dot v u).re = (dot u v).re := by rw [← dual,Complex.conj_re]
  simp only [dot_sub_r,dot_scale_r,dot_sub_l,dot_self,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.ofReal_re,h,p,t,w] at b c
  unfold mean
  exact abs_le.mpr ⟨by linarith only [b.1,c.1],by linarith only [b.2,c.2]⟩

end ClockNetwork.LampOrder
