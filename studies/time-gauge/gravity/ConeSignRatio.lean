import ConeSignBounds

/-! # Normalization and phase from a sharp support edge -/
noncomputable section
namespace ADM.Cone.KG.Sign
open MeasureTheory Set Filter
open scoped Interval
set_option maxHeartbeats 1000000

variable {g : ℝ → ℂ} {P w : Field} {a b t B R K M ε : ℝ}

/-- The initial profile vanishes from t onwards. At the point a its
amplitude bounds the whole tail, so the L¹ mass is small relative to it. -/
structure Tip (g : ℝ → ℂ) (a t b : ℝ) : Prop where
  at_lt : a < t
  tb : t ≤ b
  zero : ∀ x, t ≤ x → g x = 0
  G : 0 < ‖g a‖
  W : 0 < weight g a b
  small : weight g a b ≤ ‖g a‖ * (t-a)

theorem cut_weight (hg : Continuous g) (ht : t ≤ b)
    (hz : ∀ x, t ≤ x → g x = 0) (a : ℝ) :
    weight g a t = weight g a b := by
  have e : (∫ x in t..b, ‖g x‖) = (∫ _ in t..b, (0:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    simp only [hz r hr.1, norm_zero]
  have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.norm.intervalIntegrable a t) (hg.norm.intervalIntegrable t b)
  rw [e, intervalIntegral.integral_zero, add_zero] at H
  exact H

theorem tips (he : RightEdge g B) (hg : Continuous g) (hR : 0 < R) (hε : 0 < ε) :
    ∃ a t, B-1 ≤ a ∧ a ≤ B ∧ B < t ∧ t-a < ε ∧ Tip g a t (a+R) := by
  have hcut : max (B-1) (max (B-R) (B-ε)) < B :=
    max_lt (sub_lt_self _ zero_lt_one) (max_lt (sub_lt_self _ hR) (sub_lt_self _ hε))
  obtain ⟨a,ha,haB,hG,hgG⟩ := he.peak hg hcut
  obtain ⟨ha1,har⟩ := max_lt_iff.mp ha
  obtain ⟨haR,haε⟩ := max_lt_iff.mp har
  have hw : B < min (a+R) (a+ε) := lt_min (by linarith) (by linarith)
  obtain ⟨t,ht,ht'⟩ := exists_between hw
  obtain ⟨htR,htε⟩ := lt_min_iff.mp ht'
  have hz (x : ℝ) (hx : t ≤ x) := he.vanish x (ht.trans_le hx)
  have hat := haB.trans_lt ht
  refine ⟨a,t,ha1.le,haB,ht, by linarith,hat,htR.le,hz,hG,
    weight_pos hg (hat.trans htR) hG, ?_⟩
  rw [← cut_weight hg htR.le hz]
  have h := intervalIntegral.integral_mono_on (μ := volume) hat.le (hg.norm.intervalIntegrable a t)
    (intervalIntegrable_const (c := ‖g a‖)) (fun x hx => hgG x hx.1)
  simpa only [weight, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

theorem Tip.corners (h : Tip g a t b)
    (hc : Bound a b (K * weight g a b) (w - direct g)) :
    ‖w (b,a) - g a / 2‖ ≤ K * weight g a b ∧
      ‖w (a,b) - g a / 2‖ ≤ K * weight g a b := by
  have hab := h.at_lt.le.trans h.tb
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  simpa only [Pi.sub_apply, direct, h.zero b h.tb, zero_add, add_zero] using
    And.intro (hc b hb a ha) (hc a ha b hb)

def wave (v : ℝ) (c : ℂ) (P : Field) (g : ℝ → ℂ) := series P (data v g (fun r => c*g r))

theorem approach (v : ℝ) (c : ℂ) (hp : Continuous P)
    (hg : ContDiff ℝ 2 g) (he : RightEdge g B) (hR : 0 < R) (hε : 0 < ε) :
    ∃ (a : ℝ) (u : ℂ), 0 < ‖u‖ ∧
      ‖wave v c P g (a+R,a) - u‖ ≤ ε*‖u‖ ∧
      ‖wave v c P g (a,a+R) - u‖ ≤ ε*‖u‖ := by
  obtain ⟨M,hM,hpM⟩ := bounded hp (B-1) (B+R)
  obtain ⟨K,hK,hcorr⟩ := uniform_correction v c hp hg hM hR.le
  obtain ⟨a,t,ha,haB,_,ht,h⟩ := tips he hg.continuous hR
    (show 0 < (ε/2)/K from by positivity)
  have incl : Icc a (a+R) ⊆ Icc (B-1) (B+R) := Icc_subset_Icc ha (add_le_add_right haB R)
  have hs := h.corners (hcorr a (fun x hx y hy => hpM x (incl hx) y (incl hy)))
  have hnorm : ‖g a / 2‖ = ‖g a‖ / 2 := by rw [norm_div]; norm_num
  have hw : K * weight g a (a+R) ≤ ε*‖g a / 2‖ := by
    rw [hnorm]
    calc
      _ ≤ K * (‖g a‖ * (t-a)) := mul_le_mul_of_nonneg_left h.small hK.le
      _ = K * (t-a) * ‖g a‖ := by ring
      _ ≤ ε/2 * ‖g a‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hK).mp ht).le (norm_nonneg _)
      _ = _ := by ring
  exact ⟨a,g a/2,by rw [hnorm]; exact half_pos h.G,hs.1.trans hw,hs.2.trans hw⟩

/-- Applies both to the complex ray and to the modulus profile. -/
theorem ratio_one (v : ℝ) (c : ℂ) (hp : Continuous P)
    (hg : ContDiff ℝ 2 g) (he : RightEdge g B) (hR : 0 < R)
    (F : ℂ → ℂ) (hn : ∀ u, ‖F u‖ = ‖u‖) (hl : ∀ x y, ‖F x - F y‖ ≤ ‖x-y‖)
    {z : ℂ} (hz : ∀ a, F (wave v c P g (a+R,a)) = z * F (wave v c P g (a,a+R))) :
    z = 1 := by
  by_contra h
  have hpz : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let ε := (‖z-1‖/2)/(‖z‖+1)
  obtain ⟨a,u,hu,hx,hy⟩ := approach v c hp hg he hR (show 0 < ε from by unfold ε; positivity)
  let x := wave v c P g (a+R,a)
  let y := wave v c P g (a,a+R)
  have e : (z-1) * F u = (F x - F u) - z * (F y - F u) := by
    rw [show F x = z * F y from hz a]
    ring
  have hbd : ‖z-1‖ * ‖u‖ ≤ (‖z-1‖/2) * ‖u‖ := by
    calc
      _ = ‖(z-1) * F u‖ := by rw [norm_mul, hn]
      _ ≤ ‖F x - F u‖ + ‖z * (F y - F u)‖ := by rw [e]; exact norm_sub_le _ _
      _ ≤ ε * ‖u‖ + ‖z‖ * (ε * ‖u‖) := by
        rw [norm_mul]
        exact add_le_add ((hl x u).trans hx)
          (mul_le_mul_of_nonneg_left ((hl y u).trans hy) (norm_nonneg _))
      _ = _ := by unfold ε; field_simp; ring
  exact (not_le.mpr (mul_lt_mul_of_pos_right (half_lt_self hpz) hu)) hbd

#print axioms tips
#print axioms approach
#print axioms ratio_one
end ADM.Cone.KG.Sign
