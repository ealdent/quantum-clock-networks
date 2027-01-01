import GowdyVolumeUVRowEvolve
import GowdyVolumeUVFiberGraph

/-! # The instantaneous energy graph over the signed scale line -/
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

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}

variable {y : Radiation}

def instantaneous (s b : ℝ) : Submodule ℂ (State × State) :=
  VolumeUVGraph.direct (fun k => rowGraph s k b)

theorem instantaneous_mem {x z : State} :
    (x,z) ∈ instantaneous s b ↔ ∀ᵐ k : ℝ, (x k,z k) ∈ rowGraph s k b := Iff.rfl

theorem instantaneous_closed (s b : ℝ) :
    IsClosed (instantaneous s b : Set (State × State)) :=
  VolumeUVGraph.direct_closed _ (ae_of_all _ fun k => rowGraph_closed s k b)

theorem instantaneous_symmetric (s b : ℝ) (x y z w : State)
    (hx : (x,y) ∈ instantaneous s b) (hz : (z,w) ∈ instantaneous s b) :
    ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ := by
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  exact VolumeUVGraph.direct_symm (fun k => rowGraph s k b)
    (hne.mono fun _ hk => rowGraph_symmetric s b hk) x y z w hx hz

theorem packet_instant {p : Weyl.H} (hf : ∀ n, ∃ z, f.val n = ray z)
    (ht : ∀ᵐ k : ℝ, Tendsto (fun J => p k • velocity s k a b f J) atTop
      (𝓝 (deriv (orbit s a (tensor p (Product.ket f))) b k))) :
    (orbit s a (tensor p (Product.ket f)) b,
      Complex.I • deriv (orbit s a (tensor p (Product.ket f))) b) ∈ instantaneous s b := by
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  apply instantaneous_mem.mpr
  filter_upwards [inFrame_tensor s a (Product.ket f) p b,ht,hne,
    Lp.coeFn_smul Complex.I (deriv (orbit s a (tensor p (Product.ket f))) b)] with k hc hv hk hi
  change orbit s a (tensor p (Product.ket f)) b k = _ at hc
  obtain ⟨v,hv',_⟩ := wave_velocity s a b hk hf
  rw [hc,hi,Pi.smul_apply,tendsto_nhds_unique hv (hv'.const_smul (p k)),smul_comm Complex.I]
  exact (rowGraph s k b).smul_mem (p k) (row_wave s a b hk hf hv')

#print axioms instantaneous
#print axioms instantaneous_mem
#print axioms instantaneous_closed
#print axioms instantaneous_symmetric
#print axioms packet_instant

end ADM.Gowdy.VolumeUV
