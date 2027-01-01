import GowdyVolumeUVFlowBase

/-! # Strong convergence and the exact displacement before phase subtraction -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

theorem k_nonzero : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp

def cutFibre (r : ℝ → ℝ) (J : ℕ) (a b k : ℝ) : Op Radiation :=
  phased (k * (r b - r a)) (cutoff ground (dressed k a b) J)

def rawFibre (r : ℝ → ℝ) (J : ℕ) (a b k : ℝ) : Op Radiation :=
  phased (k * (r b - r a)) (cutoff ground (bare k a b) J)

theorem cut_regular (r : ℝ → ℝ) (J : ℕ) (a b : ℝ) :
    VolumeUVDirect.Regular (cutFibre r J a b) := by
  intro k hk x
  have hc : ContinuousAt (fun j => cutoff ground (dressed j a b) J x) k :=
    Product.cutoff_tendsto ground (fun j => dressed j a b) (dressed k a b)
      (fun n v => (dressed_continuousAt (p := (k,a,b)) hk n v).comp
        (f := fun j => (j,a,b)) (continuousAt_id.prodMk_nhds continuousAt_const)) J x
  exact (phase_cont.continuousAt.comp (continuousAt_id.mul continuousAt_const)).smul hc

theorem raw_regular (r : ℝ → ℝ) (J : ℕ) (a b : ℝ) :
    VolumeUVDirect.Regular (rawFibre r J a b) := by
  intro k hk x
  have hc : ContinuousAt (fun j => cutoff ground (bare j a b) J x) k :=
    Product.cutoff_tendsto ground (fun j => bare j a b) (bare k a b)
      (fun n v => (bare_continuousAt (p := (k,a,b)) hk n v).comp
        (f := fun j => (j,a,b)) (continuousAt_id.prodMk_nhds continuousAt_const)) J x
  exact (phase_cont.continuousAt.comp (continuousAt_id.mul continuousAt_const)).smul hc

def cut (r : ℝ → ℝ) (J : ℕ) (a b : ℝ) : Op State :=
  direct (cutFibre r J a b) (cut_regular r J a b)

/-- Here raw already subtracts the instantaneous oscillator zero point. -/
def raw (r : ℝ → ℝ) (J : ℕ) (a b : ℝ) : Op State :=
  direct (rawFibre r J a b) (raw_regular r J a b)

theorem cut_tendsto (r : ℝ → ℝ) (a b : ℝ) (x : State) :
    Tendsto (fun J => cut r J a b x) atTop (𝓝 (flow r a b x)) := by
  refine direct_tendsto (U := fun J => cutFibre r J a b) (fun _ => cut_regular _ _ _ _)
    (calibrated_regular r a b) ?_ x
  intro k _ y
  exact (tower_tendsto k a b y).const_smul (phase (k * (r b - r a)))

theorem raw_shift (r : ℝ → ℝ) (J : ℕ) (a b : ℝ) (x : State) :
    raw r J a b x = ArealFree.W 0 (delta a b * «partial» J) (cut r J a b x) := by
  apply Lp.ext
  filter_upwards [k_nonzero,direct_ae (raw_regular r J a b) x,direct_ae (cut_regular r J a b) x,
    ArealFree.W_ae 0 (delta a b * «partial» J) (cut r J a b x)] with k hk hx hy hw
  unfold raw
  rw [hw,zero_div,sub_zero,hx]
  unfold cut
  rw [hy,rawFibre,cutFibre,phased_apply,phased_apply,cutoff_drift hk,smul_comm,
    mul_comm k (delta a b * «partial» J)]

#print axioms k_nonzero
#print axioms cut_regular
#print axioms raw_regular
#print axioms cut
#print axioms raw
#print axioms cut_tendsto
#print axioms raw_shift

end ADM.Gowdy.VolumeUV
