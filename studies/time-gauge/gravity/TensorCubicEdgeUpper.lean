import TensorCubicEdgeGain

/-! # Three subtractions suffice on the full translation-invariant tensor lattice -/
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

namespace Edge
open Scan
variable {r : ℝ}

theorem corrected_bound (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s t : ℝ) :
    ∃ M : ℝ, ∀ g : Triad, ‖corrected s t c f 3 g‖^2 ≤
      M * (1 / ((frequencies g).sum^4 * (frequencies g).prod)) := by
  obtain ⟨C,hC,h⟩ := rest_decay hf hc s t 3
  obtain ⟨D,hD,d⟩ := V_bound
  refine ⟨(C*D*strength c)^2,fun g => ?_⟩
  let T := frequencies g
  have ht := T.positive
  have hp := T.prod_pos
  have he := gain_id c g
  change ‖gain c g‖^2 * T.prod^3 = _ at he
  rw [corrected,remainder,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (frequencies g).positive,mul_one_div]
  apply (le_div_iff₀ (mul_pos (pow_pos ht _) hp)).mpr
  calc
    _ = ‖gain c g‖^2 * ‖rest s t c f 3 T * T.sum‖^2 * T.prod / T.sum^4 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
      unfold T at *
      field_simp
    _ ≤ ‖gain c g‖^2 * (C*T.prod)^2 * T.prod / T.sum^4 := by
      have := h T (discrete g)
      gcongr
    _ = C^2 * (‖gain c g‖^2 * T.prod^3) / T.sum^4 := by ring
    _ = C^2 * (|V g|^2 * strength c^2) / T.sum^4 := by rw [he]
    _ ≤ C^2 * ((D*T.sum^2)^2 * strength c^2) / T.sum^4 := by
      have : |V g| ≤ D*T.sum^2 := d _
      gcongr
    _ = _ := by field_simp

def terms (e : Catalog) (s t c : ℝ) (f : ℝ → ℂ) (n : ℕ) (g : Ordered e) :=
  corrected s t c f n g.val

theorem summable (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (e : Catalog) (s t : ℝ) :
    Summable (fun g => ‖terms e s t c f 3 g‖^2) := by
  obtain ⟨M,b⟩ := corrected_bound hf hc s t
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun g => b g.val)
    ((Shell.upper e).mul_left M)

theorem unchanged {n : ℕ} (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0)
    (hs : Silent f s n) (ht : Silent f t n) (g : Triad) :
    transition s t c f g = corrected s t c f n g := by
  have h := correct hf hc s t n g
  simpa only [localTerm,trace_zero ht hf hc,trace_zero hs hf hc,
    mul_zero,sub_zero] using h

theorem sufficient (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (e : Catalog)
    (hs : Silent f s 3) (ht : Silent f t 3) :
    Summable (fun g => ‖data e s t c f g‖^2) := by
  simpa only [data,unchanged hf hc hs ht,terms] using summable hf hc e s t

#print axioms corrected_bound
#print axioms summable
#print axioms sufficient

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
