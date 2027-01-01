import SliceSignedMomentConcentration

/-! # Ratios of shifted moments and of positive weighted moments -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Endpoint
open scoped Topology
set_option maxHeartbeats 700000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  {m : Mean Ω} {a w : C(Ω,ℝ)}

private theorem tendsto_shift (k : ℕ) : Tendsto (fun n : ℕ => n-k) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+k)] with n hn
  omega

private theorem linear_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => (((n-k:ℕ):ℝ)+1) / ((n:ℝ)+1)) atTop (𝓝 1) := by
  have hq : Tendsto (fun n : ℕ => 1 - (k:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x:=(1:ℝ)) |>.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (k:ℝ))
  apply hq.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [Nat.cast_sub hn]
  field_simp
  ring

namespace Peak
variable (p : Peak m a)
include p

theorem concentration_weighted (hw : ∀ ξ ∈ m.support, 0 < w ξ)
    {f : C(Ω,ℝ)} (hf : ∀ ξ ∈ m.support, a ξ = 1 → f ξ = 0) :
    Tendsto (fun n => Y m a f n / Y m a w n) atTop (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := p.bounds hw
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun n => ‖Y m a f n / M m a n‖ / c) atTop (𝓝 0) := by
    simpa only [Y,norm_zero,zero_div] using (p.concentration hf).norm.div_const c
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_of_pos (p.Y_pos hw n),
    abs_of_pos (p.M_pos n),show |Y m a f n| / M m a n / c = |Y m a f n| / (c*M m a n) by ring]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc (p.M_pos n)) (he n).1

theorem Y_ratio (hw : ∀ ξ ∈ m.support, 0 < w ξ) (k : ℕ) :
    Tendsto (fun n => Y m a w (n-k) / Y m a w n) atTop (𝓝 1) := by
  have he : ∀ ξ ∈ m.support, a ξ = 1 → (w*a^k-w) ξ = 0 := by
    intro ξ _ hξ
    simp [hξ]
  have ht : Tendsto (fun n => 1 + Y m a (w*a^k-w) (n-k) / Y m a w (n-k)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,add_zero] using
      ((p.concentration_weighted hw he).comp (tendsto_shift k)).const_add (1:ℝ)
  have hs := ht.inv₀ (by norm_num)
  rw [inv_one] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  have hi : Y m a (w*a^k-w) (n-k) = Y m a w n - Y m a w (n-k) := by
    rw [Y,sub_mul,mul_assoc,← pow_add,Nat.add_sub_of_le hn,map_sub]
    rfl
  have hnz := (p.Y_pos hw (n-k)).ne'
  rw [hi,sub_div,div_self hnz,add_sub_cancel,inv_div]

theorem M_ratio (k : ℕ) :
    Tendsto (fun n => M m a (n-k) / M m a n) atTop (𝓝 1) := by
  simpa only [Y,M,one_mul] using p.Y_ratio (w:=1) (fun _ _ => zero_lt_one) k

theorem j_ratio (hw : ∀ ξ ∈ m.support, 0 < w ξ) (k : ℕ) :
    Tendsto (fun n => j m a w (n-k) / j m a w n) atTop (𝓝 1) := by
  have ht := (linear_ratio k).mul (p.Y_ratio hw k)
  rw [one_mul] at ht
  exact ht.congr' (Eventually.of_forall fun n => by simp only [j,div_mul_div_comm])

end Peak
#print axioms Peak.concentration_weighted
#print axioms Peak.M_ratio
#print axioms Peak.Y_ratio
#print axioms Peak.j_ratio
end ADM.Slice.Signed
