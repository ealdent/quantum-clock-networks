import SplitGaussianWindowBessel

/-! # Integrating a finite Bessel inequality over a moving interval -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}

variable {R D η : ℝ} {n : ℕ} {K : Set H}

variable {a b : ℝ}

/-- Enlarge the integration window to include every backward translation.
Its length at most doubles. -/
theorem shift_integral {f : ℝ → ℝ} {C : ℝ} {d : ℕ → ℝ}
    (hc : Continuous f) (hf : ∀ t, 0 ≤ f t) (hab : a ≤ b)
    (hd : ∀ i ∈ range n, 0 ≤ d i ∧ d i ≤ b-a)
    (hb : ∀ t, (∑ i ∈ range n, f (t+d i)) ≤ C) :
    (n:ℝ) * (∫ t in a..b, f t) ≤ 2 * (b-a) * C := by
  let l := a - (b-a)
  have hl : l ≤ b := by unfold l; linarith
  have he (i : ℕ) (hi : i ∈ range n) :
      (∫ t in a..b, f t) ≤ ∫ t in l..b, f (t+d i) := by
    rw [intervalIntegral.integral_comp_add_right]
    obtain ⟨hi₁,hi₂⟩ := hd i hi
    exact intervalIntegral.integral_mono_interval (by unfold l; linarith) hab (by linarith)
      (Eventually.of_forall hf) (hc.intervalIntegrable _ _)
  have h₁ := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul] at h₁
  have hcont (i : ℕ) : Continuous (fun t => f (t+d i)) :=
    hc.comp (continuous_id.add continuous_const)
  have hsum : Continuous (fun t => ∑ i ∈ range n, f (t+d i)) :=
    continuous_finset_sum _ (fun i _ => hcont i)
  have h₂ : (∫ t in l..b, ∑ i ∈ range n, f (t+d i)) ≤ ∫ _ in l..b, C :=
    intervalIntegral.integral_mono_on hl (hsum.intervalIntegrable l b)
      intervalIntegrable_const (fun t _ => hb t)
  rw [intervalIntegral.integral_finset_sum (fun i _ => (hcont i).intervalIntegrable l b),
    intervalIntegral.integral_const,smul_eq_mul,show b-l = 2*(b-a) by unfold l; ring] at h₂
  exact h₁.trans h₂

variable {W : ℝ → Slice.Pair.Op H} {v : H}

/-- Transition probability per unit time between fixed states. -/
def window (W : ℝ → Slice.Pair.Op H) (v y : H) (a b : ℝ) :=
  (∫ t in a..b, ‖⟪v,W t y⟫_ℂ‖^2) / (b-a)

theorem window_nonneg (W : ℝ → Slice.Pair.Op H) (v y : H) (hab : a ≤ b) :
    0 ≤ window W v y a b :=
  div_nonneg (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)) (sub_nonneg.mpr hab)

/-- A finite window bound with a free coherence parameter. -/
theorem window_bessel (hw : Slice.GroupLaw W) (hR : 0 < R) (hv : ‖v‖ ≤ R)
    (hη : 0 ≤ η) (hn : 0 < n) {d : ℕ → ℝ}
    (hab : a < b) (hd : ∀ i ∈ range n, 0 ≤ d i ∧ d i ≤ b-a)
    (hc : ∀ i ∈ range n, ∀ k ∈ range n, i ≠ k →
      ‖⟪W (-(d i)) v,W (-(d k)) v⟫_ℂ‖ ≤ η) (y : H) :
    window W v y a b ≤ 2*(R^2 + (n:ℝ)^2*η)/n * ‖y‖^2 := by
  let f := fun t => ‖⟪v,W t y⟫_ℂ‖^2
  have hcont : Continuous f :=
    (continuous_const.inner (𝕜:=ℂ) (hw.joint.comp (continuous_id.prodMk continuous_const))).norm.pow 2
  have hsum (t : ℝ) : (∑ i ∈ range n, f (t+d i)) ≤ (R^2 + (n:ℝ)^2 * η) * ‖y‖^2 := by
    have hb := finite_bessel (x:=fun i => W (-(d i)) v) hR hη (W t y)
      (fun _ _ => (unitary_norm hw _ _).trans_le hv) hc
    simp only [hw.reverse_inner,←ContinuousLinearMap.mul_apply,←hw.add,unitary_norm hw] at hb
    simpa only [f,add_comm t] using hb
  have he := shift_integral hcont (fun _ => sq_nonneg _) hab.le hd hsum
  unfold window
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (sub_pos.mpr hab) (by positivity)]
  unfold f at he
  linarith only [he]

#print axioms shift_integral
#print axioms window
#print axioms window_nonneg
#print axioms window_bessel
end ADM.SplitWick.Recovery
