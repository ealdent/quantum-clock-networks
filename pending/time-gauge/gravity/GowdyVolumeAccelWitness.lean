import GowdyVolumeAccelClock
import GowdyVolumeAccelPrepare

/-! # Positive velocity with locally concave mean log volume

All the same initial preparations work at any initial log area. The
momentum support can lie entirely on either side of zero.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 630000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier (fourier tensor tensor_ae tensor_norm)
open VolumeTrace Set

variable {l r : ℝ} {f g : Weyl.H} {A : Model E} {u : E}

structure Witness (A : Model E) (l r : ℝ) (x : Kin E) : Prop where
  norm_one : ‖x‖ = 1
  support : ∀ a b : ℝ, ∀ᵐ k : ℝ, k ∉ Icc l r → (history A).U a b x k = 0
  finite : ∀ a b, First (fourier ((history A).U a b x))
  speed : ∀ a b, 3/4 ≤ deriv (clock A a x) b
  increasing : ∀ a, StrictMono (clock A a x)
  negative : ∀ a, deriv (deriv (clock A a x)) a < 0
  concave : ∀ a, ∃ d : ℝ, 0 < d ∧ StrictConcaveOn ℝ (Ioo (a-d) (a+d)) (clock A a x)
  nonconvex : ∀ a, ¬ ConvexOn ℝ univ (clock A a x)

omit [CompleteSpace E] in
theorem prepared_band (h : Prepared l r f g) (u : E) :
    Band (|l|+|r|) (tensor f u) ∧ Band (|l|+|r|) (tensor g u) := by
  have he : Icc l r ⊆ Icc (-(|l|+|r|)) (|l|+|r|) :=
    Icc_subset_Icc (by linarith [neg_le_abs l,abs_nonneg r])
      (by linarith [le_abs_self r,abs_nonneg l])
  constructor
  · filter_upwards [h.support,tensor_ae f u] with k hk ht hm
    rw [ht,(hk (mt (@he k) hm)).1,zero_smul]
  · filter_upwards [h.support,tensor_ae g u] with k hk ht hm
    rw [ht,(hk (mt (@he k) hm)).2,zero_smul]

theorem prepared_support (A : Model E) (h : Prepared l r f g) (u : E) (a b : ℝ) :
    ∀ᵐ k : ℝ, k ∉ Icc l r → (history A).U a b (tensor f u) k = 0 := by
  filter_upwards [h.support,tensor_ae f u,total_ae A a b (tensor f u)]
    with k hk ht he hm
  change total A a b (tensor f u) k = 0
  rw [he,ht,(hk hm).1,zero_smul,map_zero,smul_zero]

theorem prepared_rate (S : Expansion A) (h : Prepared l r f g) (u : E) (a : ℝ) :
    deriv (deriv (clock A a (tensor f u))) a = ‖g‖^2 * mean (numerator A a) u := by
  obtain ⟨hx,hz⟩ := prepared_band h u
  rw [(clock_second S a a (add_nonneg (abs_nonneg l) (abs_nonneg r))
    (h.reciprocal.tensor_eq u) hx hz (first_tensor h.finite u)).deriv,packet_initial]

theorem witness_prepared (S : Expansion A) (h : Prepared l r f g) (hu : ‖u‖ = 1)
    (hn : ∀ a, mean (numerator A a) u < 0) : Witness A l r (tensor f u) := by
  have hx : ‖tensor f u‖ = 1 := by rw [tensor_norm,h.norm_one,hu,mul_one]
  have hR := add_nonneg (abs_nonneg l) (abs_nonneg r)
  obtain ⟨hb,hb'⟩ := prepared_band h u
  have hz : TimesK (tensor g u) (tensor f u) := h.reciprocal.tensor_eq u
  have hf := first_tensor h.finite u
  have hlo (a b : ℝ) := clock_lower S a b hR hz hb hb' hf hx
  have hn' (a : ℝ) : packetAcceleration A a (tensor g u) a < 0 := by
    rw [packet_initial]
    exact mul_neg_of_pos_of_neg
      (sq_pos_of_pos (norm_pos_iff.mpr (reciprocal_ne h.norm_one h.reciprocal))) (hn a)
  have ha (a : ℝ) : deriv (deriv (clock A a (tensor f u))) a < 0 := by
    rw [(clock_second S a a hR hz hb hb' hf).deriv]
    exact hn' a
  refine ⟨hx,prepared_support A h u,fun a b => first_preserved S a b hR hz hb hb' hf,
    hlo,fun a => strictMono_of_deriv_pos (fun b => lt_of_lt_of_le (by norm_num) (hlo a b)),
    ha,fun a => concave_near S hR hz hb hb' hf (hn' a),?_⟩
  intro a hc
  have hm := hc.monotoneOn_deriv (fun b _ =>
    (clock_derivative S a b hR hz hb hb' hf).differentiableAt)
  have hm' : Monotone (deriv (clock A a (tensor f u))) :=
    fun b c hbc => hm (mem_univ b) (mem_univ c) hbc
  exact (ha a).not_ge hm'.deriv_nonneg

theorem witness_states (S : Expansion A) (hs : Signed A (-1)) :
    ∃ u : E, ‖u‖ = 1 ∧
      (∀ a k : ℝ, k ≠ 0 → deriv (velocity A k a u) a < 0) ∧
      ∀ (l r : ℝ) (f g : Weyl.H), Prepared l r f g → Witness A l r (tensor f u) := by
  obtain ⟨u,hu,hu'⟩ := hs
  refine ⟨u,hu,fun a _ hk => ?_,fun _ _ _ _ h => witness_prepared S h hu fun a => ?_⟩
  · simpa using fibre_sign S hk (hu' a)
  · simpa using hu' a

theorem exists_witness (S : Expansion A) (hs : Signed A (-1)) (hlr : l < r) :
    ∃ x : Kin E, Witness A l r x := by
  obtain ⟨u,_,_,hu⟩ := witness_states S hs
  obtain ⟨f,g,hfg⟩ := prepare hlr
  exact ⟨tensor f u,hu l r f g hfg⟩


#print axioms Witness
#print axioms prepared_band
#print axioms prepared_support
#print axioms prepared_rate
#print axioms witness_prepared
#print axioms witness_states
#print axioms exists_witness
end ADM.Gowdy.VolumeAccel
