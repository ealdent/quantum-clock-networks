import GowdyVolumeUVRowBase

/-! # Density and symmetry of the instantaneous energy graph -/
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

theorem rowPairs_symmetric (s b : ℝ) (hk : k ≠ 0) (x y z w : Radiation)
    (hx : (x,y) ∈ rowPairs s k b) (hz : (z,w) ∈ rowPairs s k b) :
    ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ := by
  have hd := (rowPairs_launch hk hx).inner ℂ (rowPairs_launch hk hz)
  have he : (fun t => ⟪wave s b x t k,wave s b z t k⟫_ℂ) = fun _ => ⟪x,z⟫_ℂ :=
    funext fun t => (phased (k*(s*t-s*b)) (smoothTower k b t)).inner_map_map x z
  rw [he] at hd
  have hv := hd.unique (hasDerivAt_const _ _)
  rw [wave,wave,smoothTower_self,smoothTower_self,sub_self,mul_zero,phase_zero,one_smul,one_smul,
    inner_smul_right,inner_smul_left,map_neg,Complex.conj_I,neg_neg,neg_mul,
    add_comm,← sub_eq_add_neg,← mul_sub] at hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left Complex.I_ne_zero)

theorem rowGraph_symmetric (s b : ℝ) (hk : k ≠ 0) (x y z w : Radiation)
    (hx : (x,y) ∈ rowGraph s k b) (hz : (z,w) ∈ rowGraph s k b) :
    ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ :=
  VolumeUVGraph.close_symmetric _ (rowPairs_symmetric s b hk) x y z w hx hz

theorem rowGraph_closed (s k b : ℝ) :
    IsClosed (rowGraph s k b : Set (Radiation × Radiation)) := isClosed_closure

theorem rowGraph_mem {x z : Radiation} (hp : (x,z) ∈ rowPairs s k b) :
    (x,z) ∈ rowGraph s k b := subset_closure (Submodule.subset_span hp)

theorem rowGraph_dense (s b : ℝ) (hk : k ≠ 0) :
    Dense {x : Radiation | ∃ y, (x,y) ∈ rowGraph s k b} := by
  let D := (rowGraph s k b).map (LinearMap.fst ℂ Radiation Radiation)
  let C := D.topologicalClosure
  have hm {x y : Radiation} (h : (x,y) ∈ rowGraph s k b) : x ∈ C :=
    subset_closure (show x ∈ D from ⟨(x,y),h,rfl⟩)
  intro x
  have hc : x ∈ C := by
    refine ray_word_induction (fun z => z ∈ C) isClosed_closure C.zero_mem
      (fun _ _ => C.add_mem) (fun c _ => C.smul_mem c) ?_ x
    intro f hf
    obtain ⟨y,hy,_⟩ := row_launch hk b hf
    exact hm (y := energyAt s k (Product.ket f) y) (rowGraph_mem ⟨f,hf,y,hy,rfl⟩)
  refine closure_mono (s := (D : Set Radiation)) ?_ hc
  rintro _ ⟨⟨z,w⟩,hp,rfl⟩
  exact ⟨w,hp⟩

#print axioms rowPairs_symmetric
#print axioms rowGraph_symmetric
#print axioms rowGraph_closed
#print axioms rowGraph_mem
#print axioms rowGraph_dense

end ADM.Gowdy.VolumeUV
