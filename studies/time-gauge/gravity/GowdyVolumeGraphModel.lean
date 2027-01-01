import GowdyVolumeGraphGenerator

/-! # The positive wave contribution and the bounded model -/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {N : ℕ} [NeZero N] (A : Lattice N E)

theorem square_inner (B : E →L[ℂ] E) (x : E) :
    (⟪x,square B x⟫_ℂ).re = ‖B x‖^2 := by
  rw [square,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (B x)

def siteEnergy (b : ℝ) (i : ZMod N) (x : E) :=
  ‖A.p i x‖^2 + ‖Real.exp b • diff A.q i x‖^2 +
    ‖Real.exp b • A.down i (A.M i x)‖^2 + ‖A.up i (diff A.ψ i x)‖^2

theorem cell_inner (b : ℝ) (i : ZMod N) (x : E) :
    (⟪x,cell A b i x⟫_ℂ).re = siteEnergy A b i x := by
  rw [cell_squares]
  simp only [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,square_inner,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,siteEnergy]

theorem siteEnergy_nonneg (b : ℝ) (i : ZMod N) (x : E) : 0 ≤ siteEnergy A b i x := by
  unfold siteEnergy
  positivity

theorem C_inner (b : ℝ) (x : E) :
    (⟪x,C A b x⟫_ℂ).re = (2*Real.pi*spacing N) * ∑ i, siteEnergy A b i x := by
  rw [C,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => cell_inner A b i x)

theorem C_pos (b : ℝ) (x : E) : 0 ≤ (⟪x,C A b x⟫_ℂ).re := by
  rw [C_inner]
  exact mul_nonneg (mul_nonneg (by positivity) (spacing_pos N).le)
    (Finset.sum_nonneg fun i _ => siteEnergy_nonneg A b i x)

def model : Model E where
  P _ := P A
  C := C A
  P_cont := continuous_const
  C_cont := C_cont A
  P_sa _ := P_sa A
  C_sa := C_sa A
  C_pos := C_pos A

#print axioms square_inner
#print axioms siteEnergy
#print axioms cell_inner
#print axioms siteEnergy_nonneg
#print axioms C_inner
#print axioms C_pos
#print axioms model

end ADM.Gowdy.VolumeGraph
