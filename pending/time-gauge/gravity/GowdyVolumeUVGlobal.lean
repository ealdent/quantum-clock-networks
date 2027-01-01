import GowdyVolumeUVGlobalWave
import GowdyVolumeUVDiagonal

/-! # A dense family differentiable at every time and preserved by evolution -/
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

def orbit (s a : ℝ) (x : State) (b : ℝ) : State :=
  inFrame (fun t => s*t) a b x

abbrev allData (s a : ℝ) := data s a univ

theorem mem_allData {x : State} :
    x ∈ allData s a ↔ Differentiable ℝ (orbit s a x) := by
  rw [mem_data]
  exact ⟨fun h b => h b (mem_univ b),fun h b _ => h b⟩

theorem global_packets (s A : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) (p : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 p) ∧ (∀ N, ∀ᵐ k : ℝ, p k = 0 → g N k = 0) ∧
      ∀ N : ℕ, tensor (g N) (Product.ket f) ∈ allData s A ∧
        ∀ b : ℝ, ∀ᵐ k : ℝ, Tendsto (fun J => g N k • velocity s k A b f J) atTop
          (𝓝 (deriv (orbit s A (tensor (g N) (Product.ket f))) b k)) := by
  obtain ⟨g,hg,hs,he⟩ := VolumeUVSlab.all_packets_support
    (wave_measurable s A (Product.ket f)) (wave_continuous s A (Product.ket f))
    (wave_uniform s A hf) (wave_all s A hf) p
  refine ⟨g,hg,hs,fun N => ?_⟩
  have hn := he N (orbit s A (tensor (g N) (Product.ket f))) (inFrame_tensor s A _ _)
  refine ⟨mem_allData.mpr (fun b => (hn b).1),fun b => ?_⟩
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [(hn b).2,hne] with k h hk
  obtain ⟨_,ht,hd⟩ := wave_velocity s A b hk hf
  rw [h,hd.deriv]
  exact tendsto_const_nhds.smul ht

theorem allData_dense (s a : ℝ) : Dense (allData s a : Set State) := by
  apply packet_dense
  intro v hv p
  obtain ⟨g,hg,_,hm⟩ := global_packets s a hv p
  exact ⟨g,hg,fun n => (hm n).1⟩

theorem orbit_self (s a : ℝ) (x : State) : orbit s a x a = x := inFrame_self _ _ _

theorem orbit_restart (s a b : ℝ) (x : State) :
    orbit s b (orbit s a x b) = orbit s a x := by
  funext t
  exact inFrame_comp _ _ _ _ _

theorem orbit_mem (s a b : ℝ) (x : State) :
    orbit s a x b ∈ allData s b ↔ x ∈ allData s a := by
  rw [mem_allData,mem_allData,orbit_restart]

theorem orbit_onto (s a b : ℝ) :
    (fun x => orbit s a x b) '' (allData s a : Set State) = (allData s b : Set State) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (orbit_mem s a b y).mpr hy
  · intro hx
    refine ⟨orbit s b x a,(orbit_mem s b a x).mpr hx,?_⟩
    change orbit s a (orbit s b x a) b = x
    rw [orbit_restart,orbit_self]

#print axioms orbit
#print axioms mem_allData
#print axioms global_packets
#print axioms allData_dense
#print axioms orbit_self
#print axioms orbit_restart
#print axioms orbit_mem
#print axioms orbit_onto

end ADM.Gowdy.VolumeUV
