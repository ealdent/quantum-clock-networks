import GowdyVolumeBlockData
import GowdyVolumeLocalClosed

/-! # An intrinsic local graph on admissible volume data

Only the first component must have a locally absolutely continuous
representative. Its derivative is specified by a locally integrable
sum. The terms in the sum need not separately be globally square
integrable. The second component is tested almost everywhere. -/

noncomputable section
namespace ADM.Gowdy.VolumeLocal
open Filter Set MeasureTheory History
open VolumeProp VolumeFlow VolumeTrace VolumeCurrent VolumeChart VolumeUnitary
open VolumeLocalClosed (HasLocal)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {A : Model E}
  (G : Factor A F)

/-- The log-area derivative of the first component of X, given Y as
candidate image under the log-volume generator. -/
def rate (b : ℝ) (X Y : Fibre E F) : E :=
  (-Complex.I) • (A.P b X.ofLp.1 +
    (Real.sqrt α : ℂ) • ContinuousLinearMap.adjoint (G.B b) X.ofLp.2) +
  (Complex.I * (α : ℂ)) • Y.ofLp.1

/-- The local equations use neither Fourier cutoffs nor derivatives of B. -/
def Local (X Y : Data G) : Prop :=
  (∀ᵐ b : ℝ, (Y.val b).ofLp.2 =
    (Real.sqrt α : ℂ)⁻¹ • G.B b (X.val b).ofLp.1) ∧
  HasLocal (fun b => (X.val b).ofLp.1) (fun b => rate G b (X.val b) (Y.val b))

section
variable (E F)

def first : Fibre E F →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E F).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

private def second : Fibre E F →L[ℂ] F :=
  (ContinuousLinearMap.snd ℂ E F).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

end

private def driver (b : ℝ) : Fibre E F →L[ℂ] E :=
  (-Complex.I) • ((A.P b).comp (first E F) +
    (Real.sqrt α : ℂ) • (ContinuousLinearMap.adjoint (G.B b)).comp (second E F))

private theorem driver_cont : Continuous (driver G) := by
  have ha : Continuous (fun b => ContinuousLinearMap.adjoint (G.B b)) :=
    ContinuousLinearMap.adjoint.continuous.comp G.cont
  exact ((A.P_cont.clm_comp continuous_const).add
    ((ha.clm_comp continuous_const).const_smul (Real.sqrt α : ℂ))).const_smul (-Complex.I)

theorem rate_cont {u v : ℝ → Fibre E F} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun b => rate G b (u b) (v b)) :=
  ((driver_cont G).clm_apply hu).add
    (((first E F).continuous.comp hv).const_smul (Complex.I * (α : ℂ)))

theorem closed : IsClosed {p : Data G × Data G | Local G p.1 p.2} := by
  have hx : Continuous (fun p : Data G × Data G => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun p : Data G × Data G => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have ha := (VolumeLocalClosed.ae_closed_two (fun _ => second E F)
    (fun b => (Real.sqrt α : ℂ)⁻¹ • (G.B b).comp (first E F))).preimage (hy.prodMk hx)
  have hb := (VolumeLocalClosed.closed (first E F) (driver G)
    ((Complex.I * (α : ℂ)) • first E F) (driver_cont G)).preimage (hx.prodMk hy)
  exact ha.inter hb

#print axioms rate
#print axioms Local
#print axioms first
#print axioms rate_cont
#print axioms closed

end ADM.Gowdy.VolumeLocal
