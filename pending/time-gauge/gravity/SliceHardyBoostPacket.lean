import SliceHardyBoostBase

/-! Normalized positive-energy packets with one common choice of boost index. -/
noncomputable section
namespace ADM.Slice.Hardy
open MeasureTheory Set Filter Shift
open scoped Topology InnerProductSpace Classical
set_option maxHeartbeats 1000000

/-- Fixed unit vector for cutoffs with vanishing retained part. -/
def fallback : Space := by
  refine ⟨Gowdy.Weyl.fourier.symm (pulse 0 1),?_⟩
  rw [mem_iff,LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [pulse_supported 0 1] with r hr h using hr (fun hm => h.not_ge hm.1)

theorem fallback_unit : ‖fallback‖ = 1 := by
  change ‖Gowdy.Weyl.fourier.symm (pulse 0 1)‖ = 1
  rw [LinearIsometryEquiv.norm_map,pulse_norm zero_le_one,sub_zero,Real.sqrt_one]

def packet (n : ℕ) (x : H) : Space :=
  if ‖lift n x‖ = 0 then fallback else (‖lift n x‖ : ℂ)⁻¹ • lift n x

theorem packet_unit (n : ℕ) (x : H) : ‖packet n x‖ = 1 := by
  unfold packet
  split
  · exact fallback_unit
  · rename_i hn
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hn]

private theorem normalization_gap (n : ℕ) (x : H) :
    ‖packet n x - lift n x‖ = |1 - ‖lift n x‖| := by
  unfold packet
  split
  · rename_i hn
    rw [hn,sub_zero,abs_one,norm_eq_zero.mp hn,sub_zero,fallback_unit]
  · rename_i hn
    let s := ‖lift n x‖
    have hs : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    have he : (s:ℂ)⁻¹ • lift n x - lift n x =
        ((((1 - s : ℝ) : ℂ) / (s : ℂ)) • lift n x) := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_div,one_div,div_self hs,sub_smul,one_smul]
    rw [he,norm_smul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ s from norm_nonneg _),div_mul_cancel₀ _ hn]

/-- Normalization costs at most one further copy of the discarded norm.
The bound includes the fallback case. -/
theorem packet_error_le (n : ℕ) {x : H} (hx : ‖x‖ = 1) :
    ‖embed (packet n x) - Gowdy.Weyl.W 0 (n:ℝ) x‖ ≤
      2 * ‖discarded n (Gowdy.Weyl.fourier x)‖ := by
  have h := abs_norm_sub_norm_le (Gowdy.Weyl.W 0 (n:ℝ) x) (embed (lift n x))
  rw [LinearIsometryEquiv.norm_map,hx,LinearIsometry.norm_map,norm_sub_rev,
    ← normalization_gap] at h
  rw [← lift_error_eq,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (embed (lift n x)) _).trans ?_
  rw [← map_sub,LinearIsometry.norm_map]
  exact add_le_add h le_rfl

theorem packet_error {x : H} (hx : ‖x‖ = 1) :
    Tendsto (fun n : ℕ => ‖embed (packet n x) - Gowdy.Weyl.W 0 (n:ℝ) x‖) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => packet_error_le n hx)
  simpa using (discarded_tendsto (Gowdy.Weyl.fourier x)).const_mul 2

theorem exists_packets {x : H} (hx : ‖x‖ = 1) :
    ∃ v : ℕ → Space, (∀ n, ‖v n‖ = 1) ∧
      Tendsto (fun n : ℕ => ‖embed (v n) - Gowdy.Weyl.W 0 (n:ℝ) x‖) atTop (𝓝 0) :=
  ⟨fun n => packet n x,fun n => packet_unit n x,packet_error hx⟩

#print axioms fallback_unit
#print axioms packet_unit
#print axioms packet_error_le
#print axioms packet_error
#print axioms exists_packets

end ADM.Slice.Hardy
