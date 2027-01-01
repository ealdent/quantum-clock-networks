import GowdyVolumeUVFieldError
import GowdyVolumeUVFrameDense

/-! # Dense input space with a finite excited frequency band -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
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
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

def tailData : Submodule ℂ State where
  carrier := {x | ∃ M, Tail M x}
  zero_mem' := by
    refine ⟨0,?_⟩
    filter_upwards [Lp.coeFn_zero Radiation 2 (volume : Measure ℝ)] with k hk
    rw [hk]
    exact fun _ _ => map_zero _
  add_mem' := by
    rintro x y ⟨M,hM⟩ ⟨N,hN⟩
    refine ⟨max M N,?_⟩
    filter_upwards [hM,hN,Lp.coeFn_add x y] with k hx hy ha
    rw [ha]
    intro i hi
    change Product.one _ _ _ (x k + y k) = x k + y k
    rw [map_add,hx i (le_of_max_le_left hi),hy i (le_of_max_le_right hi)]
  smul_mem' := by
    rintro c x ⟨M,hM⟩
    refine ⟨M,?_⟩
    filter_upwards [hM,Lp.coeFn_smul c x] with k hx ha
    rw [ha]
    intro i hi
    change Product.one _ _ _ (c • x k) = c • x k
    rw [map_smul,hx i hi]

theorem tail_dense : Dense (tailData : Set State) := by
  apply packet_dense
  intro f _ p
  refine ⟨fun _ => p,tendsto_const_nhds,fun _ => ⟨Product.level f,?_⟩⟩
  have hf := Product.tail_of_word f (Product.after_level f)
  filter_upwards [tensor_ae p (Product.ket f)] with k hk
  rw [hk]
  intro i hi
  rw [map_smul,hf i hi]

#print axioms tail_dense

end ADM.Gowdy.VolumeUV.Field
