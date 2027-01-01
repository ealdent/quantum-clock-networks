import GowdyVolumeUVGlobalProduct
import GowdyVolumeUVSpinOver
import GowdyVolumeUVTowerLip
import GowdyVolumeUVFrame
import GowdyVolumeUVShearGenerator

/-! # Strong Schrödinger equation on evolved radiation words at every time -/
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

def siteSpeed (k a b : ℝ) (f : Word ground) (n : ℕ) : Oscillator :=
  ∑' j : ℕ, smoothRow (omega k n) b (smoothSite k a b n (f.val n)) j • ket j

def inserted (k a b : ℝ) (f : Word ground) (n : ℕ) : Radiation :=
  smoothTower k a b (slot f n ((smoothSite k a b n).symm (siteSpeed k a b f n)))

theorem site_strong (hk : k ≠ 0) (a b : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) (n : ℕ) :
    HasDerivAt (fun t => smoothSite k a t n (f.val n)) (siteSpeed k a b f n) b := by
  obtain ⟨z,hz⟩ := hf n
  simp only [siteSpeed,hz]
  exact (smooth_site_jacobi hk a b n z).strong

theorem tower_strong (hk : k ≠ 0) (a b : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) :
    ∃ y : Radiation, Tendsto (fun N => ∑ n ∈ Finset.range N, inserted k a b f n)
      atTop (𝓝 y) ∧ HasDerivAt (fun t => smoothTower k a t (Product.ket f)) y b := by
  let L := min a b - 1
  let U := max a b + 1
  have hl : L ≤ a := by unfold L; linarith [min_le_left a b]
  have hu : a ≤ U := by unfold U; linarith [le_max_left a b]
  have hb : b ∈ Ioo L U := by
    constructor
    · unfold L; linarith [min_le_right a b]
    · unfold U; linarith [le_max_right a b]
  obtain ⟨w,hw,h0,he⟩ := spin_over hk a L U hl hu (reference ground)
    (fun _ => ⟨vacLabel,ray_vacLabel.symm⟩)
  refine VolumeUVProduct.moving_word (V := fun t => smoothSite k a t)
    (f := f) (d := siteSpeed k a b f) (smoothAdmissible k a)
    (smoothSite_continuous k a) (site_strong hk a b hf) hw h0 ?_
  filter_upwards [Icc_mem_nhds hb.1 hb.2] with t ht using he t ht b (Ioo_subset_Icc_self hb)

theorem tower_diff (hk : k ≠ 0) (a : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) :
    Differentiable ℝ (fun t => smoothTower k a t (Product.ket f)) := by
  intro b
  obtain ⟨_,_,hd⟩ := tower_strong hk a b hf
  exact hd.differentiableAt

theorem tower_uniform (hk : k ≠ 0) (a L U : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
       ‖smoothTower k a b (Product.ket f) - smoothTower k a c (Product.ket f)‖ ≤ C * |b-c| := by
  obtain ⟨w,hw,h0,he⟩ := spin_over hk a (min L a) (max U a)
    (min_le_right _ _) (le_max_right _ _) f hf
  have hn (n : ℕ) : ‖f.val n‖ = 1 := by
    obtain ⟨z,hz⟩ := hf n
    rw [hz,ray_norm]
  have hs : Icc L U ⊆ Icc (min L a) (max U a) := Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
  exact VolumeUVProduct.tower_lip (f := f) (V := fun t => smoothSite k a t) hn
    (fun b => smoothTower_tendsto k a b (Product.ket f)) hw h0
    (fun b hb c hc => he b (hs hb) c (hs hc))

#print axioms siteSpeed
#print axioms inserted
#print axioms site_strong
#print axioms tower_strong
#print axioms tower_diff
#print axioms tower_uniform

end ADM.Gowdy.VolumeUV
