import TensorCubicInverse

/-! # Faithfulness of the physical time-window response, even after discarding low frequencies -/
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

namespace Scan

variable {p : ℝ → ℂ}

theorem difference (h : Bump s t f) (hp : Bump s t p) : Bump s t (f-p) := by
  refine ⟨h.regular.sub hp.regular,?_,?_⟩
  · simpa only [sub_zero] using h.left.sub hp.left
  · simpa only [sub_zero] using h.right.sub hp.right

theorem transition_sub (h : Bump s t f) (hp : Bump s t p) (hc : c ≠ 0) (e : Catalog) (g : Triad) :
    transition s t c (f-p) g = transition s t c f g - transition s t c p g := by
  rw [← integrated_source (difference h hp) hc g e,← integrated_source h hc g e,
    ← integrated_source hp hc g e]
  simp only [Pi.sub_apply,sub_mul]
  exact intervalIntegral.integral_sub
    ((h.regular.continuous.mul (rate_continuous e g hc)).intervalIntegrable _ _)
    ((hp.regular.continuous.mul (rate_continuous e g hc)).intervalIntegrable _ _)

/-- For every positive integer transverse offset, it suffices to compare
the high-frequency tail of one nonvanishing polarization per triangle. -/
theorem identifies (h : Bump s t f) (hp : Bump s t p) (hc : c ≠ 0)
    (hst : s < t) (e : Catalog) (u : ℝ)
    (hz : ∀ j : ℕ, 1 ≤ j → ∀ᶠ n : ℕ in atTop, ∃ g,
      RightTriangle (Real.sqrt ((n:ℝ)^2+(j:ℝ)^2)) g ∧
      ⟪g.excited e c u,pulse e s t c u f⟫_ℂ = ⟪g.excited e c u,pulse e s t c u p⟫_ℂ) :
    EqOn f p (Icc s t) := by
  have hh : EqOn (f-p) 0 (Icc s t) := by
    apply determined (difference h hp) hc hst
    intro j hj
    filter_upwards [hz j hj] with n hn
    obtain ⟨g,hg,he⟩ := hn
    rw [Bump.read_transition e u h hc,Bump.read_transition e u hp hc] at he
    exact ⟨g,hg,by rw [transition_sub h hp hc e,he,sub_self]⟩
  exact fun _ hr => sub_eq_zero.mp (hh hr)

theorem from_all (h : Bump s t f) (hp : Bump s t p) (hc : c ≠ 0)
    (hst : s < t) (e : Catalog) (u : ℝ)
    (he : ∀ g : Triad, transition s t c f g = transition s t c p g) :
    EqOn f p (Icc s t) := by
  apply identifies h hp hc hst e u
  intro j _
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨g,hg⟩ := Rotate.samples_all n j hn
  refine ⟨g,hg,?_⟩
  rw [Bump.read_transition e u h hc,Bump.read_transition e u hp hc,he]

theorem pulse_iff (h : Bump s t f) (hp : Bump s t p) (hc : c ≠ 0)
    (hst : s < t) (e : Catalog) (u : ℝ) :
    pulse e s t c u f = pulse e s t c u p ↔ EqOn f p (Icc s t) := by
  constructor
  · intro he
    apply from_all h hp hc hst e u
    intro g
    rw [← Bump.read_transition e u h hc,← Bump.read_transition e u hp hc,he]
  · intro he
    have hd : data e s t c f = data e s t c p := by
      funext g
      rw [data,data,← integrated_source h hc _ e,← integrated_source hp hc _ e]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hst.le] at hr
      dsimp only
      rw [he hr]
    rw [pulse,pulse,hd]

#print axioms identifies
#print axioms from_all
#print axioms pulse_iff

end Scan

end Window

end ADM.Quantum.HJ.TensorCubic
