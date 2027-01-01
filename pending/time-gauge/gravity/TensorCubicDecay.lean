import TensorCubicPowers
import TensorCubicGrowth
import DeSitterBurst

/-! # The switched Einstein amplitudes decay to every order on the full lattice -/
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

theorem multiplier_le (c : ℝ) (g : Triad) :
    ‖multiplier c (frequencies g)‖ ≤ Real.sqrt (2*hubble c^6) := by
  have h1 (a : Site) : 1 ≤ siteK a := TensorForm.K_ge_one _
  have h : 1 ≤ (frequencies g).prod :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (h1 g.a) (h1 g.b)) (h1 g.d)
  apply Real.le_sqrt_of_sq_le
  rw [multiplier_sq]
  exact div_le_self (by positivity) (one_le_pow₀ h)

theorem Bump.decay (h : Bump s t f) (hc : c ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Triad, ‖transition s t c f g‖ ≤ C / (Burst.sumK g)^m := by
  obtain ⟨C,hC,r⟩ := h.contribution_bound hc (m+2)
  obtain ⟨D,hD,d⟩ := V_bound
  refine ⟨D * Real.sqrt (2*hubble c^6) * C,by positivity,fun g => ?_⟩
  let T := frequencies g
  rw [le_div_iff₀ (pow_pos (Burst.sumK_pos g) _),transition,norm_mul,norm_mul,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ D*T.sum^2 * Real.sqrt (2*hubble c^6) * ‖contribution s t c f T‖ * T.sum^m := by
      have hp := T.positive
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (d g)
        (multiplier_le c g) (norm_nonneg _) (by positivity)) (norm_nonneg _))
        (pow_nonneg hp.le _)
    _ = D * Real.sqrt (2*hubble c^6) * (‖contribution s t c f T‖ * T.sum^(m+2)) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (r T) (by positivity)

def data (e : Catalog) (s t c : ℝ) (f : ℝ → ℂ) (g : Ordered e) := transition s t c f g.val

theorem Bump.summable (h : Bump s t f) (hc : c ≠ 0) (e : Catalog) :
    Summable (fun g => ‖data e s t c f g‖^2) := by
  obtain ⟨C,_,b⟩ := h.decay hc 4
  exact Burst.summable e _ C (fun g => b g.val)

#print axioms multiplier_le
#print axioms Bump.decay
#print axioms Bump.summable

end Window

end ADM.Quantum.HJ.TensorCubic
