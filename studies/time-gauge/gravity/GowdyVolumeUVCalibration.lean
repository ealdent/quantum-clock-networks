import GowdyVolumeUVFutureGlobal
import GowdyBinaryFringe
import GowdyVolumeUVFieldMean

/-! # Two preparations with one common list of real-port probabilities have the same area -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}

variable {G : ℝ → ℝ}

variable {V : ℝ → ℝ → Op State} {c : ℝ}

open History (Dynamics)
variable {D E : Dynamics State}

open Binary (fringe fringe_ext fringe_eq)
open Field (observable point)

def calibration (s : ℝ) : ℝ := 2 * Real.exp (-s)

theorem calibration_cont : Continuous calibration := by unfold calibration; fun_prop

theorem calibration_ne (s : ℝ) : calibration s ≠ 0 := by unfold calibration; positivity

theorem detector (s : ℝ) (n : ℕ) : field n (calibration s) = observable s n := rfl

/-- Use one real-port statistic per harmonic, allowing different input states. -/
theorem area_ext {s t : ℝ} {x y : State} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ∀ n, fringe (observable s n) true x = fringe (observable t n) true y) :
    s = t := by
  have hn (n : ℕ) : (⟪x,observable s n x⟫_ℂ).re = (⟪y,observable t n y⟫_ℂ).re := by
    have he := h n
    rw [fringe_eq,fringe_eq,hx,hy,if_pos rfl,if_pos rfl,← inner_conj_symm (𝕜 := ℂ) (observable s n x),
      ← inner_conj_symm (𝕜 := ℂ) (observable t n y),Complex.conj_re,Complex.conj_re] at he
    linarith
  have hc (u : ℝ) (z : State) (hz : ‖z‖ = 1) :
      Tendsto (fun N => (⟪z,Field.average u N z⟫_ℂ).re) atTop (𝓝 (point u).re) := by
    have ht := (tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) (Field.strong u z)
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,hz] at ht
    simpa only [Function.comp_def,RCLike.ofReal_one,one_pow,mul_one] using
      (Complex.continuous_re.tendsto _).comp ht
  apply Field.response_strict.injective
  refine tendsto_nhds_unique (hc s x hx) ((hc t y hy).congr fun N => ?_)
  simp only [Field.average,Binary.average,inner_smul_right,inner_sum,Complex.mul_re,
    Complex.re_sum,Complex.inv_im,Complex.natCast_im,neg_zero,zero_div,zero_mul,sub_zero,hn]

#print axioms calibration_cont
#print axioms calibration_ne
#print axioms detector
#print axioms area_ext

end ADM.Gowdy.VolumeUV.Rigidity
