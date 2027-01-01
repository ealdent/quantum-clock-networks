import ModularTime.AreaShiftScale

/-! The finite price comparison, now in units of speed per step. The only
spectral inputs are the chord endpoint, the floor, and the uniform error. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {q B u v δ : ℝ} {D : ℝ → ℝ}

theorem target_change (hq : 16 ≤ q) (hu : 0 ≤ u) (hl : u ≤ v) (hv : v ≤ π) :
    |target q u-target q v| ≤ 2*(v-u) := by
  have hp : 0 < q := by linarith
  have hz := hu.trans hl
  have hx : u/π ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hu pi_pos.le,(div_le_one pi_pos).mpr (hl.trans hv)⟩
  have hy : v/π ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hz pi_pos.le,(div_le_one pi_pos).mpr hv⟩
  have ha := (correction_range hx).1
  have hb := (correction_range hy).1
  have hc := correction_lip hx hy
  rw [← sub_div,abs_div,abs_of_pos pi_pos,abs_of_nonpos (sub_nonpos.mpr hl),
    neg_sub] at hc
  have hg : |fraction q (u/π)-fraction q (v/π)| ≤ v-u := by
    have he : fraction q (u/π)-fraction q (v/π) =
        q*π*(correction (v/π)-correction (u/π))/
        ((q+correction (v/π))*(q+correction (u/π))) := by
      unfold fraction
      field_simp
      ring
    rw [he,abs_div,abs_mul,abs_of_pos (by positivity : 0 < q*π),
      abs_of_pos (by positivity : 0 < (q+correction (v/π))*(q+correction (u/π))),
      abs_sub_comm]
    have hq' : π^2/8 ≤ q := by nlinarith [pi_lt_four,pi_pos]
    apply le_trans (b := q*π*(q*((v-u)/π))/(q*q))
    · apply div_le_div₀ (by have := sub_nonneg.mpr hl; positivity) _ (by positivity)
      · gcongr <;> linarith
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hc.trans (mul_le_mul_of_nonneg_right hq' (div_nonneg (sub_nonneg.mpr hl)
        pi_pos.le))
    field_simp
    exact le_rfl
  unfold target
  rw [min_eq_left hx.2,min_eq_left hy.2,max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [abs_le] at hg ⊢
  constructor <;> linarith only [hg.1,hg.2,hl]

theorem price_step (h : Edge D) (h1 : D 1 = endChord q) (hq : 16 ≤ q)
    (he : δ ≤ 1/q) (hd : ∀ x ∈ Icc (0:ℝ) 1, |D x-linear q x| ≤ δ) (hb : 0 ≤ B) :
    |value D (beta q B)-target q (q*B)| ≤ δ+76/q^2 := by
  have hp : 0 < q := by linarith
  have a := estimate h (h1.le.trans (cap hq)) hq he hd
  rcases le_total B (π/q) with hh|hh
  · obtain ⟨hz,hl,hr⟩ := step_error hq hb hh
    have hu : q*B ≤ π := by rw [mul_comm]; exact (le_div_iff₀ hp).mp hh
    apply (abs_sub_le _ (target q (beta q B)) _).trans
    rw [show 76/q^2=68/q^2+2*(4/q^2) by ring]
    linarith only [price_chord a hp hz,target_change hq hz hl hu,hr]
  rw [h.inactive (h1.le.trans (off hq hh)),target_off hq hh,sub_zero,abs_zero]
  have := a.error
  positivity

end ModularTime.Gowdy.HistoryReader.Shift
