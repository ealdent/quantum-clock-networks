import TensorCubicMoment
import TensorCubicPulse
import EinsteinRotated

/-! # The right-triangle channels determine a compact temporal coupling -/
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

theorem recover (h : Bump s t f) (hc : c ≠ 0) (hst : s < t)
    (hz : transform s t c (effective c f) = 0) : EqOn f 0 (Icc s t) := by
  have hw : EqOn (Window.raise c f) 0 (Icc s t) := by
    apply WindowMoments.unique hst (eta_cont c) (strict c) (eta_ne hc) (h.raise c).regular.continuous
    filter_upwards [eventually_ge_atTop (8:ℕ)] with m hm
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ m)
    subst m
    have hh : J s t c (effective c f) (n+3) = 0 :=
      moments_zero hst.le (cont h hc) c hz _
    rw [effective_J h hc] at hh
    exact (mul_eq_zero.mp hh).resolve_left (factor_ne hm)
  intro r hr
  exact (mul_eq_zero.mp (hw hr)).resolve_right (Complex.ofReal_ne_zero.mpr (size_pos c r).ne')

def RightTriangle (x : ℝ) (g : Triad) :=
  V g ≠ 0 ∧ siteK g.a = 3*x ∧ siteK g.b = 4*x ∧ siteK g.d = 5*x

theorem observed (h : Bump s t f) (hc : c ≠ 0) {x : ℝ} {g : Triad}
    (hg : RightTriangle x g) :
    transition s t c f g = Complex.I * V g * multiplier c (frequencies g) *
      transform s t c (effective c f) x := by
  rcases hg with ⟨_,ha,hb,hd⟩
  have he : (frequencies g).sum = 12*x := by simp only [frequencies,Triple.sum,ha,hb,hd]; ring
  have hp : (frequencies g).pairs = 47*x^2 := by simp only [frequencies,Triple.pairs,ha,hb,hd]; ring
  have hz : (frequencies g).prod = 60*x^3 := by simp only [frequencies,Triple.prod,ha,hb,hd]; ring
  rw [transition,contribution,spectrum h hc,he,hp,hz,combine]
  push_cast
  ring

theorem nonzero (hc : c ≠ 0) (g : Triad) (hg : V g ≠ 0) :
    Complex.I * V g * multiplier c (frequencies g) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hg)) ?_
  intro e
  have p := (frequencies g).prod_pos
  have q := Complex.ofReal_ne_zero.mp (rate_ne hc)
  have v : 0 < ‖multiplier c (frequencies g)‖^2 := by rw [multiplier_sq]; positivity
  simp [e] at v

theorem determined (h : Bump s t f) (hc : c ≠ 0) (hst : s < t)
    (hz : ∀ j : ℕ, 1 ≤ j → ∀ᶠ n : ℕ in atTop,
      ∃ g, RightTriangle (Real.sqrt ((n:ℝ)^2+(j:ℝ)^2)) g ∧ transition s t c f g = 0) :
    EqOn f 0 (Icc s t) := by
  apply recover h hc hst
  apply zero_transform hst (cont h hc)
  intro j hj
  filter_upwards [hz j hj] with n hn
  obtain ⟨g,hg,he⟩ := hn
  rw [observed h hc hg] at he
  exact (mul_eq_zero.mp he).resolve_left (nonzero hc g hg.1)

#print axioms recover
#print axioms observed
#print axioms determined

end Scan

end Window

end ADM.Quantum.HJ.TensorCubic
