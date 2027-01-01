import ConeInject
import ConeHilbert
import VolumeClock

/-! # An injective bounded observation at every positive volume

The extra scale only changes the success probability of a measurement.
It disappears on conditioning. No norm-continuous inverse is assumed.
-/
noncomputable section
namespace ADM.Cone.Volume
open KG KG.Observe MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000

variable {v κ q V : ℝ}

theorem U_regular (κ : ℝ) (hq : 0 ≤ q) : Regular (U κ q) := by
  refine ⟨U_c1 κ q,fun p => ?_,fun t x => ?_⟩
  · unfold U
    have ha : 0 ≤ κ^2 * Real.exp (2*p.1) := by positivity
    have hb : 0 ≤ q * Real.exp (4*p.1/3) * p.2^2 := by positivity
    linarith
  · have he : HasDerivAt (fun s => U κ q (s,x))
        (2 * (κ^2 * Real.exp (2*t)) + 4/3 * (q * Real.exp (4*t/3) * x^2)) t := by
      convert ((((((hasDerivAt_id' t).const_mul 2).exp).const_mul (κ^2)).add
        (((((hasDerivAt_id' t).const_mul 4).div_const 3).exp.const_mul q).mul_const
          (x^2))).sub_const (1/4)) using 1
      ring
    rw [he.deriv]
    have ha : 0 ≤ κ^2 * Real.exp (2*t) := by positivity
    have hb : 0 ≤ q * Real.exp (4*t/3) * x^2 := by positivity
    dsimp only [U]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem U_quadratic (κ q : ℝ) (s : ℝ) : ∃ a b : ℝ, ∀ x, U κ q (s,x) = a + b*x^2 :=
  ⟨κ^2 * Real.exp (2*s) - 1/4,q * Real.exp (4*s/3),fun x => by unfold U; ring⟩

def gain (κ s : ℝ) := (Real.sqrt (constant κ s))⁻¹

theorem gain_pos (κ s : ℝ) : 0 < gain κ s := inv_pos.mpr
  (Real.sqrt_pos.2 (constant_pos κ s))

theorem gain_continuous (κ : ℝ) : Continuous (gain κ) :=
  (constant_continuous κ).sqrt.inv₀ (fun t => (Real.sqrt_pos.2 (constant_pos κ t)).ne')

def observe (hv : v ≠ 0) (hq : 0 ≤ q) (κ s : ℝ) : H →L[ℂ] H :=
  (gain κ s : ℂ) • T hv (U_regular κ hq) κ s

theorem observe_bound (hv : v ≠ 0) (hq : 0 ≤ q) (κ s : ℝ) (w : H) :
    ‖observe hv hq κ s w‖ ≤ ‖w‖ := by
  rw [observe, ContinuousLinearMap.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (gain_pos _ _), gain, inv_mul_le_iff₀
      (Real.sqrt_pos.2 (constant_pos _ _))]
  exact (T hv (U_regular κ hq) κ s).le_of_opNorm_le (T_norm_le _ _ _ _) w

theorem observe_injective (hv : v ≠ 0) (hq : 0 ≤ q) (hk : κ ≠ 0) (s : ℝ) :
    Function.Injective (observe hv hq κ s) := by
  intro w u he
  simp only [observe, ContinuousLinearMap.smul_apply] at he
  exact T_injective_quadratic hv (U_regular κ hq) (U_quadratic κ q) hk s
    (smul_right_injective _ (Complex.ofReal_ne_zero.mpr (gain_pos κ s).ne') he)

theorem observe_continuous (hv : v ≠ 0) (hq : 0 ≤ q) (κ : ℝ) (w : H) :
    Continuous (fun s => observe hv hq κ s w) :=
  (Complex.continuous_ofReal.comp (gain_continuous κ)).smul
    (T_continuous hv (U_regular κ hq) κ w)

theorem observe_position (hv : v ≠ 0) (hq : 0 ≤ q) (s : ℝ) (f : KG.State v (U κ q) κ) :
    observe hv hq κ s (position 0 f) = (gain κ s : ℂ) • position s f := by
  rw [observe, ContinuousLinearMap.smul_apply, T_position]

#print axioms U_regular
#print axioms U_quadratic
#print axioms observe_bound
#print axioms observe_injective
#print axioms observe_continuous
#print axioms observe_position
end ADM.Cone.Volume
