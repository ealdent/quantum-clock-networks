import GowdyVolumeUVDerivativeProduct
import GowdyVolumeUVSmoothBound
import GowdyVolumeUVShearTower
import GowdyVolumeUVRiemannTail

/-! # Differentiate the new chart with all harmonics present -/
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

open Product (Word reference slot)
variable {k a A : ℝ}

theorem smooth_weight (A K : ℝ) :
    ∃ w : ℕ → ℝ, Summable w ∧
      ∀ᶠ b in 𝓝 A, ∀ {k : ℝ}, k ≠ 0 → |k| ≤ K → ∀ n : ℕ,
        ‖⟪ground.val,smoothSite k A b n ground.val⟫_ℂ - 1‖ ≤ w n * |b-A|^2 := by
  obtain ⟨C,ε,hC,hε,he⟩ := smoothSite_bound A K
  refine ⟨fun n => C / ((n:ℝ)+1)^2,VolumeUVRiemann.summable (B := C) (fun n => ?_),?_⟩
  · rw [abs_of_nonneg (by positivity : 0 ≤ C / ((n:ℝ)+1)^2)]
  · filter_upwards [Metric.ball_mem_nhds A hε] with b hb
    rw [Metric.mem_ball,Real.dist_eq] at hb
    intro k hk hK n
    have hh := he hk hK hb.le n
    rw [add_sub_cancel] at hh
    exact hh

theorem smooth_word (hk : k ≠ 0) (a : ℝ) (f : Word ground) (d : ℕ → Oscillator)
    (hd : ∀ n, HasDerivAt (fun b => smoothSite k a b n (f.val n)) (d n) a) :
    ∃ y : Radiation,
      Tendsto (fun N => ∑ n ∈ Finset.range N, slot f n (d n)) atTop (𝓝 y) ∧
      HasDerivAt (fun b => smoothTower k a b (Product.ket f)) y a := by
  obtain ⟨w,hw,he⟩ := smooth_weight a |k|
  exact VolumeUVProduct.product_derivative (f := f) (U := fun b => smoothSite k a b)
    (smoothSite_self k a) (smoothSite_continuous k a) hd
    (fun b => smoothTower_tendsto k a b (Product.ket f)) hw
    (he.mono fun _ hh => hh hk le_rfl)

theorem smooth_word_ray (hk : k ≠ 0) (a : ℝ) (f : Word ground)
    (hf : ∀ n, ∃ z, f.val n = ray z) :
    DifferentiableAt ℝ (fun b => smoothTower k a b (Product.ket f)) a := by
  have hd (n : ℕ) : ∃ d : Oscillator,
      HasDerivAt (fun b => smoothSite k a b n (f.val n)) d a := by
    obtain ⟨z,hz⟩ := hf n
    rw [hz]
    exact ⟨_,(smooth_site_jacobi hk a a n z).strong⟩
  choose d hed using hd
  obtain ⟨_,_,ht⟩ := smooth_word hk a f d hed
  exact ht.differentiableAt

#print axioms smooth_weight
#print axioms smooth_word
#print axioms smooth_word_ray

end ADM.Gowdy.VolumeUV
