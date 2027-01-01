import SplitRecoveryPulseLimit

/-! # Uniform separation of orbit averages on moving time intervals -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 850000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s : ℕ → ℝ} {z : ℕ → ℂ} {ψ : ℕ → ℝ → H} {C : ℝ}

theorem Moments.subseq (h : Moments A V) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    Moments (fun j => A (p j)) V where
  positive := h.positive
  symmetric j := h.symmetric (p j)
  second u w := (h.second u w).comp hp
  fourth u := by
    obtain ⟨M,hM⟩ := h.fourth u
    exact ⟨M,hp.eventually hM⟩

theorem Pulse.subseq (h : Pulse J A z ψ) (p : ℕ → ℕ) :
    Pulse J (fun j => A (p j)) (fun j => z (p j)) (fun j => ψ (p j)) where
  continuous j := h.continuous (p j)
  test j := h.test (p j)

variable [CompleteSpace H]

def mean (g : ℝ → H) (a b : ℝ) := ((b-a:ℝ):ℂ)⁻¹ • (∫ r in a..b, g r)
def border (g : ℝ → H) (a b : ℝ) := ((b-a:ℝ):ℂ)⁻¹ • (Complex.I • (g b - g a))

theorem Pulse.averaged (hp : Pulse J A z ψ) (a b : ℕ → ℝ) :
    Graph J A (fun j => mean (ψ j) (a j) (b j))
      (fun j => border (ψ j) (a j) (b j) + z j • mean (ψ j) (a j) (b j)) := by
  intro j u
  have hh := hp.integrated a b j u
  rw [inner_add_right,inner_smul_right,inner_smul_right] at hh
  dsimp only [mean,border]
  rw [inner_smul_right,←hh,inner_add_right,inner_smul_right,
    inner_smul_right,inner_smul_right,inner_smul_right]
  ring

omit [CompleteSpace H] in
theorem border_bound {g : ℝ → H} (hc : ∀ t, ‖g t‖ ≤ C) {a b : ℝ} (hab : a < b) :
    ‖border g a b‖ ≤ (2*C) / (b-a) := by
  rw [border,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab),
    norm_smul,Complex.norm_I,one_mul,div_eq_mul_inv,mul_comm,two_mul]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hc _) (hc _)))
    (inv_nonneg.mpr (sub_nonneg.mpr hab.le))

theorem Pulse.separation (hp : Pulse J A z ψ) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V) (hs : Tendsto s atTop atTop)
    (hc : ∀ j t, ‖ψ j t‖ ≤ C) {v : H} {D : ℝ} (hD : 0 < D)
    (hr : 2*C/D < Real.sqrt V * ‖v‖) :
    ∃ ε > 0, ∀ᶠ j in atTop, ∀ a b : ℝ, a < b → D ≤ (b-a) * s j →
      ε ≤ dist (mean (ψ j) a b) v := by
  by_contra! hn
  have he (k : ℕ) : ∃ j ≥ k, ∃ a b : ℝ, a < b ∧ D ≤ (b-a) * s j ∧
      dist (mean (ψ j) a b) v < 1 / ((k:ℝ)+1) := by
    have hf := hn (1 / ((k:ℝ)+1)) (by positivity)
    by_contra! hk
    exact hf (eventually_atTop.mpr ⟨k,hk⟩)
  choose p hpk a b hab hwidth hdist using he
  have hpt : Tendsto p atTop atTop := tendsto_atTop_mono hpk tendsto_id
  have hx : Tendsto (fun k => mean (ψ (p k)) (a k) (b k)) atTop (𝓝 v) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd] with k hk
    exact (hdist k).trans hk
  have hh : Moments (rescale (fun k => s (p k)) (fun k => A (p k))) V := h.subseq hpt
  have hh₁ : Centered (rescale (fun k => s (p k)) (fun k => A (p k))) :=
    centered_rescale (B:=B) (fun u w => (ha u w).comp hpt) (hs.comp hpt)
  have hz : Tendsto (normalize (fun k => s (p k)) (fun _ => (0:H))) atTop (𝓝 0) :=
    bounded_normalize (hs.comp hpt) ⟨0,Eventually.of_forall fun _ => by simp⟩
  have hu := ((hp.subseq p).averaged a b).shifted_ratio hh hJ hh₁ (hs.comp hpt) hx hz hr
  obtain ⟨k,hk,hs'⟩ := (hu.and ((hs.comp hpt).eventually (eventually_gt_atTop 0))).exists
  have hq := hk (z (p k))
  simp only [sub_zero,add_sub_cancel_right] at hq
  have hC := (norm_nonneg _).trans (hc 0 0)
  refine (not_le.mpr hq) ((div_le_div_of_nonneg_right (border_bound (hc _) (hab k)) hs'.le).trans ?_)
  rw [div_div]
  exact div_le_div_of_nonneg_left (by positivity) hD (hwidth k)

#print axioms Moments.subseq
#print axioms Pulse.subseq
#print axioms mean
#print axioms border
#print axioms Pulse.averaged
#print axioms border_bound
#print axioms Pulse.separation
end ADM.SplitWick.Recovery
