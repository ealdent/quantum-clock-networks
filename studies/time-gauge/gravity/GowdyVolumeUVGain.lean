import GowdyVolumeUVGainNorm

/-! # Extracting a single vacuum launch with strict gain

All steps use the same threshold. The selected normalized input lies
on the vacuum line and vanishes outside the input support, which need
not be a measurable set. The conclusion uses the uncompressed step.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVGain
open History MeasureTheory Filter VolumeFlow VolumeUVZeno
open ArealFourier (fourier tensor tensor_ae tensor_norm)
open VolumeUVCdf (cdf)
open scoped InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {U : ℝ → ℝ → Product.Op (Kin E)} {Ω : E}
variable {m n : ℕ} {f : Weyl.H} {x : Kin E} {S : Set ℝ} {c v : ℝ}
variable [CompleteSpace E]

private theorem strict_increment (F : ℕ → ℝ) {r : ℝ} (hn : 0 < n)
    (h : F 0 + (n:ℝ)*r < F n) : ∃ j, j < n ∧ F j + r < F (j+1) := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, one_mul] at h
    exact ⟨0, Nat.zero_lt_one, h⟩
  | succ n _ ih =>
    by_cases hp : F 0 + (n:ℝ)*r < F n
    · obtain ⟨j,hj,hj'⟩ := ih hp
      exact ⟨j, hj.trans n.lt_succ_self, hj'⟩
    refine ⟨n, n.lt_succ_self, ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at h
    exact lt_of_le_of_lt (add_le_add (not_lt.mp hp) le_rfl) h

theorem gain_window (hΩ : ‖Ω‖ = 1) (hloc : Locality U)
    (hf : ∀ᵐ k : ℝ, k ∉ S → f k = 0) (hunit : ‖f‖ = 1)
    (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m) (hv : 0 ≤ v)
    (h : cdf (tensor f Ω) c + (n:ℝ) * (v / m) <
      cdf (compressed U Ω m n (tensor f Ω)) c) :
    ∃ j : ℕ, j < n ∧ 0 ≤ (j:ℝ)/m ∧ (j:ℝ)/m < ((j+1:ℕ):ℝ)/m ∧ ((j+1:ℕ):ℝ)/m ≤ 1 ∧
    ∃ x : Kin E, ‖x‖ = 1 ∧ P Ω x = x ∧ (∀ᵐ k : ℝ, k ∉ S → x k = 0) ∧
      cdf x c + v/m < cdf (U ((j:ℝ)/m) (((j+1:ℕ):ℝ)/m) x) c := by
  let F (j : ℕ) := cdf (compressed U Ω m j (tensor f Ω)) c
  have he : F 0 + (n:ℝ) * (v/m) < F n := by
    unfold F
    rwa [compressed]
  obtain ⟨j,hj,hg⟩ := strict_increment F hn he
  obtain ⟨ha,hab,hb,_⟩ := VolumeUVZeno.partition hm ((show j+1 ≤ n from hj).trans hnm)
  refine ⟨j,hj,ha,hab,hb,?_⟩
  obtain ⟨hx,hp,hs⟩ := compressed_input hΩ hloc hf hunit m j
  unfold F at hg
  rw [compressed] at hg
  exact normalize_gain _ hx hp hs (div_nonneg hv (Nat.cast_nonneg _))
    (hg.trans_le (cdf_P_le hΩ _ _))

theorem gain (hΩ : ‖Ω‖ = 1) (hloc : Locality U)
    (hf : ∀ᵐ k : ℝ, k ∉ S → f k = 0) (hunit : ‖f‖ = 1)
    (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m) (hv : 0 ≤ v)
    (h : cdf (tensor f Ω) c + (n:ℝ) * (v / m) <
      cdf (compressed U Ω m n (tensor f Ω)) c) :
    ∃ j : ℕ, j < n ∧ ∃ x : Kin E, ‖x‖ = 1 ∧ P Ω x = x ∧
      (∀ᵐ k : ℝ, k ∉ S → x k = 0) ∧
      cdf x c + v/m < cdf (U ((j:ℝ)/m) (((j+1:ℕ):ℝ)/m) x) c := by
  obtain ⟨j,hj,_,_,_,h'⟩ := gain_window hΩ hloc hf hunit hm hn hnm hv h
  exact ⟨j,hj,h'⟩

theorem gain_tensor (hΩ : ‖Ω‖ = 1) (hloc : Locality U)
    (hf : ∀ᵐ k : ℝ, k ∉ S → f k = 0) (hunit : ‖f‖ = 1)
    (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m) (hv : 0 ≤ v)
    (h : cdf (tensor f Ω) c + (n:ℝ) * (v / m) <
      cdf (compressed U Ω m n (tensor f Ω)) c) :
    ∃ j : ℕ, j < n ∧ ∃ g : Weyl.H, ‖g‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ S → g k = 0) ∧
      cdf (tensor g Ω) c + v/m <
        cdf (U ((j:ℝ)/m) (((j+1:ℕ):ℝ)/m) (tensor g Ω)) c := by
  obtain ⟨j,hj,x,hx,hp,hs,hg⟩ := gain hΩ hloc hf hunit hm hn hnm hv h
  refine ⟨j,hj,envelope Ω x,envelope_unit hΩ hx hp,envelope_support Ω hs,?_⟩
  rwa [← P_eq_tensor, hp]

#print axioms gain_window
#print axioms gain
#print axioms gain_tensor

end ADM.Gowdy.VolumeUVGain
