import GowdyVolumeUVFrozenPath
import GowdyVolumeUVFrozenInitial
import GowdyVolumeUVRowHamiltonian

/-! # Self-adjointness of the instantaneous Gowdy row operators -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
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


theorem fixed_fibre (s b : ℝ) (hk : k ≠ 0) :
    Dense (initial (rowGraph s k b) : Set Radiation) := by
  let C := (initial (rowGraph s k b)).topologicalClosure
  intro x
  refine ray_word_induction (fun z => z ∈ C) isClosed_closure C.zero_mem
    (fun _ _ => C.add_mem) (fun c _ => C.smul_mem c) ?_ x
  intro f hf
  apply subset_closure
  refine initial_iff.mpr ⟨fun t => path s b (Product.ket f) t k,
    ⟨fun t => path_diff s b t k hf,fun t => ?_⟩,path_zero ..⟩
  obtain ⟨y,hd,hg⟩ := path_graph s b t hk hf
  rw [hd.deriv]
  exact hg

theorem fibre_selfAdjoint (s b : ℝ) (hk : k ≠ 0) :
    IsSelfAdjoint (rowGraph s k b).toLinearPMap := by
  have hg := VolumeUVGraph.symmetric_eq _ (rowGraph_dense s b hk) (rowGraph_symmetric s b hk)
  refine fixed_selfAdjoint _ hg ?_ ?_ (rowGraph_symmetric s b hk) (fixed_fibre s b hk)
  · change IsClosed ((rowGraph s k b).toLinearPMap.graph : Set (Radiation × Radiation))
    rw [hg]
    exact rowGraph_closed s k b
  · intro x y
    have h := (rowGraph s k b).toLinearPMap.mem_graph x
    have j := (rowGraph s k b).toLinearPMap.mem_graph y
    rw [hg] at h j
    exact rowGraph_symmetric s b hk _ _ _ _ h j

theorem fixed_packets (s b : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) (p : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 p) ∧
      ∀ N, tensor (g N) (Product.ket f) ∈ initial (instantaneous s b) := by
  let v := Product.ket f
  have hc (k : ℝ) : Continuous (fun t => path s b v t k) :=
    continuous_iff_continuousAt.mpr fun t => (path_diff s b t k hf).continuousAt
  have hd (t : ℝ) : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun u => path s b v u k) t :=
    Eventually.of_forall fun k => path_diff s b t k hf
  obtain ⟨g,hg,_,ha⟩ := VolumeUVSlab.all_packets_support (path_measurable s b v)
    hc (path_uniform s b hf) hd p
  refine ⟨g,hg,fun N => ?_⟩
  obtain ⟨X,hX,_⟩ := fixed_section s b v (Y := fun t k => fixedTower k b t v)
    (fun t k hk => fixed_limit hk b t v) (g N)
  have he := ha N X hX
  refine initial_iff.mpr ⟨X,⟨fun t => (he t).1,fun t => ?_⟩,?_⟩
  · have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
    apply instantaneous_mem.mpr
    filter_upwards [hX t,(he t).2,hne,Lp.coeFn_smul Complex.I (deriv X t)] with k ht hv hk hi
    obtain ⟨y,hy,hr⟩ := path_graph s b t hk hf
    change deriv X t k = g N k • deriv (fun u => path s b (Product.ket f) u k) t at hv
    rw [ht,hi,Pi.smul_apply,hv,hy.deriv,smul_comm Complex.I]
    exact (rowGraph s k b).smul_mem (g N k) hr
  · apply Lp.ext
    filter_upwards [hX 0,tensor_ae (g N) v] with k ht hv
    rw [ht,hv]
    exact congrArg (fun z : Radiation => g N k • z) (path_zero s b v k)

theorem row_selfAdjoint (s b : ℝ) : IsSelfAdjoint (rowHamiltonian s b) := by
  refine fixed_selfAdjoint _ (rowHamiltonian_graph s b) (rowHamiltonian_closed s b)
    (rowHamiltonian_symm s b) (instantaneous_symmetric s b) (packet_dense _ ?_)
  exact fun _ hf p => fixed_packets s b hf p

#print axioms fixed_fibre
#print axioms fibre_selfAdjoint
#print axioms fixed_packets
#print axioms row_selfAdjoint

end ADM.Gowdy.VolumeUV.Frozen
