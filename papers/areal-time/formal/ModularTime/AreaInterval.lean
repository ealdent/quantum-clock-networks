import ModularTime.AreaInstantPrice
import ModularTime.AreaBinary

/-! Exact minimax risk of the one-observation experiment on the
whole inverse-area interval, for raw instantaneous momenta. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Finset Real Cov
set_option maxHeartbeats 1300000

variable {I : Type*} [Fintype I] {w u : I → ℝ} {l H d E r : ℝ}

def bandPrice (w u : I → ℝ) (H d : ℝ) := ∑ i, w i * endGap (u i) H d ^ 2
def bandRate (w u : I → ℝ) (H d : ℝ) := ∑ i, w i * endRate (u i) H d
def raw (u : I → ℝ) (x : ℝ) (i : I) := curve (u i) x
def intervalRisk (w u : I → ℝ) (l H E r : ℝ) :=
  succeeds w (fun t : Set.Icc l H => raw u t) (fun t => t.val) E r

theorem band_line (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 < u i) (hd : 0 < d)
    (hh : d ≤ H) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hy' : y ≤ H) :
    bandPrice w u H d + bandRate w u H d * ((y-x)^2-d^2) ≤
      omega w (raw u y) (raw u x) := by
  unfold bandPrice bandRate omega raw
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (price_line (hu i) hd hh hx hy hy') (hw i)

theorem interval_upper [Nonempty I] (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i)
    (hl : 0 ≤ l) (hd : 0 < d) (hh : d ≤ H-l)
    (hprice : bandPrice w u H d = E) (hr : (d/2)^2 ≤ r) :
    intervalRisk w u l H E r := by
  let b := 1/(4*bandRate w u H d)
  have hp : 0 < bandRate w u H d :=
    sum_pos (fun i _ => mul_pos (hw i) (endRate_pos (hu i) hd)) univ_nonempty
  have hb : 0 ≤ b := by unfold b; positivity
  have h0 (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ H) :
      ((y-x)/2)^2 ≤ r+b*(omega w (raw u y) (raw u x)-E) := by
    have h1 := band_line (fun i => (hw i).le) hu hd (by linarith : d ≤ H) hx h hy
    rw [hprice] at h1
    have h2 : b*(bandRate w u H d * ((y-x)^2-d^2)) = ((y-x)^2-d^2)/4 := by
      unfold b
      field_simp
    linarith only [hr,h2,mul_le_mul_of_nonneg_left h1 hb]
  have h1 : b*E ≤ r := by
    have hh' := h0 l l hl le_rfl (by linarith)
    have hz : omega w (raw u l) (raw u l) = 0 := by simp [omega,rootGap]
    rw [hz] at hh'
    linarith only [hh']
  have ht : widthTest (fun t : Set.Icc l H => t.val)
      (fun t => observation w (raw u t)) E r (fun _ => b) := by
    apply support (fun i => (hw i).le) _ _ hb h1
    intro s t
    rcases le_total t.val s.val with h|h
    · exact h0 _ _ (hl.trans t.2.1) h s.2.2
    · rw [omega_comm,← neg_sub t.val s.val,neg_div,neg_sq]
      exact h0 _ _ (hl.trans s.2.1) h t.2.2
  exact ⟨_,fun t => (ht.bounds (fun t => cost_nonneg (fun i => (hw i).le) _ ) t).two⟩

theorem interval_both [Nonempty I] (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i)
    (hl : 0 ≤ l) (hd : 0 < d) (hh : d ≤ H-l)
    (hprice : bandPrice w u H d ≤ E) (hfull : d = H-l ∨ bandPrice w u H d = E) :
    intervalRisk w u l H E r ↔ (d/2)^2 ≤ r := by
  constructor
  · intro h
    let s : Set.Icc l H := ⟨H,by constructor <;> linarith⟩
    let t : Set.Icc l H := ⟨H-d,by constructor <;> linarith⟩
    have hc : 1 * omega w (raw u s) (raw u t) ≤ E := by rw [one_mul]; exact hprice
    have he := share_lower h s t (by simp : (1:ℝ) ∈ Set.Icc (0:ℝ) 1) hc
    change 1*((H-(H-d))/2)^2 ≤ r at he
    rwa [one_mul,sub_sub_cancel] at he
  intro hr
  rcases hfull with he|he
  · refine ⟨fun _ => (l+H)/2,fun t x y a _ _ => ?_⟩
    have hb : |(l+H)/2-t.val| ≤ d/2 := by
      rw [abs_le]
      constructor <;> linarith only [he,t.2.1,t.2.2]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at h2
    linarith only [hr,h2]
  · exact interval_upper hw hu hl hd hh he hr

theorem interval_exact [Nonempty I] (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i)
    (hl : 0 ≤ l) (hH : l < H) (he : 0 < E) :
    ∃ d ∈ Set.Ioc 0 (H-l), bandPrice w u H d ≤ E ∧
      (d = H-l ∨ bandPrice w u H d = E) ∧
      ∀ r, intervalRisk w u l H E r ↔ (d/2)^2 ≤ r := by
  rcases le_total (bandPrice w u H (H-l)) E with h|h
  · exact ⟨H-l,⟨sub_pos.mpr hH,le_rfl⟩,h,Or.inl rfl,
      fun _ => interval_both hw hu hl (sub_pos.mpr hH) le_rfl h (Or.inl rfl)⟩
  have h0 : bandPrice w u H 0 = 0 := by simp [bandPrice,endGap,rootGap]
  have hc : Continuous (bandPrice w u H) := continuous_finset_sum _ fun i _ =>
    continuous_const.mul ((continuous_iff_continuousAt.mpr
      (fun x => (end_deriv (u i) H x).continuousAt)).pow 2)
  obtain ⟨d,hd,hp⟩ := intermediate_value_Icc (sub_pos.mpr hH).le hc.continuousOn
    (show E ∈ Set.Icc (bandPrice w u H 0) (bandPrice w u H (H-l)) from
      ⟨h0.trans_le he.le,h⟩)
  have hpos : 0 < d := hd.1.lt_of_ne (by rintro rfl; linarith)
  exact ⟨d,⟨hpos,hd.2⟩,hp.le,Or.inr hp,
    fun _ => interval_both hw hu hl hpos hd.2 hp.le (Or.inr hp)⟩

end ModularTime.Gowdy.Shared
