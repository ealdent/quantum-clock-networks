import GowdyVolumeUVFrameBase
import GowdyVolumeUVFrameFibre
import GowdyVolumeUVFrameDense
import GowdyVolumeUVLocalize
import GowdyVolumeUVSectionDeriv

/-! # A dense linear domain for the changed dynamics on genuine wave packets -/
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

theorem inFrame_tensor (s A : ℝ) (v : Radiation) (f : Weyl.H) (b : ℝ) :
    ∀ᵐ k : ℝ, inFrame (fun t => s*t) A b (tensor f v) k = f k • wave s A v b k := by
  filter_upwards [inFrame_ae (fun t => s*t) A b (tensor f v),tensor_ae f v] with k hk hv
  rw [hk,hv,map_smul,smul_comm,wave]

def data (s A : ℝ) (T : Set ℝ) : Submodule ℂ State where
  carrier := {x | ∀ b ∈ T, DifferentiableAt ℝ (fun t => inFrame (fun r => s*r) A t x) b}
  zero_mem' := by
    intro b _
    simp only [map_zero]
    exact differentiableAt_const _
  add_mem' := by
    intro x y hx hy b hb
    simp only [map_add]
    exact (hx b hb).add (hy b hb)
  smul_mem' := by
    intro c x hx b hb
    simp only [map_smul]
    exact (hx b hb).const_smul c

theorem mem_data {T : Set ℝ} {x : State} :
    x ∈ data s A T ↔
      ∀ b ∈ T, DifferentiableAt ℝ (fun t => inFrame (fun r => s*r) A t x) b := Iff.rfl

theorem data_launch (s A : ℝ) : Dense (data s A {A} : Set State) := by
  apply packet_dense
  intro v hv f
  obtain ⟨g,hg,hb⟩ := VolumeUVLocalize.packets (wave_measurable s A (Product.ket v))
    (wave_continuous s A (Product.ket v)) (wave_launch s A v hv) f
  refine ⟨g,hg,fun N => mem_data.mpr ?_⟩
  rintro b (rfl : b = A)
  exact VolumeUVSectionDeriv.differentiate
    (inFrame_tensor s b (Product.ket v) (g N)) (wave_launch s b v hv) (hb N)

#print axioms inFrame_tensor
#print axioms data
#print axioms mem_data
#print axioms data_launch

end ADM.Gowdy.VolumeUV
