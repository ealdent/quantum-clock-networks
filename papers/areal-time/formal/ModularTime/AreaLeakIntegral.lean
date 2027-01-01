import ModularTime.AreaLeakGaussian

/-! Rescaled integral limit including the leading coefficient. The input
amplitudes may vary with the index and already include a cutoff. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Leakage
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {r : ℕ → ℝ} {A : ℕ → ℝ → ℝ} {M L : ℝ}

theorem shape_meas (r : ℝ) : Measurable (shape r) := by unfold shape point; fun_prop

theorem scaled_limit (hr : Tendsto r atTop atTop)
    (ha : ∀ n, Measurable (A n)) (hb : ∀ n x, |A n x| ≤ M)
    (ht : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ x, A n x * shape (r n) x) atTop (𝓝 (L*√π)) := by
  have hi : Integrable (fun x : ℝ => exp (-x^2)) volume := by
    simpa using integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)
  have hl : (∫ x : ℝ, L * exp (-x^2)) = L * √π := by
    rw [integral_const_mul]
    simpa using congrArg (fun a => L*a) (integral_gaussian 1)
  rw [← hl]
  refine tendsto_integral_of_dominated_convergence (fun x => M*exp (-x^2))
    (fun n => ((ha n).mul (shape_meas _)).aestronglyMeasurable) (hi.const_mul _) ?_
    (Eventually.of_forall fun x => (ht x).mul (shape_limit hr x))
  intro n
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < shape (r n) x from exp_pos _)]
  exact mul_le_mul (hb n x) (shape_le _ _) (exp_pos _).le
    ((abs_nonneg _).trans (hb n x))

def central (A : ℕ → ℝ → ℝ) (r : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  (Icc (-r n/2) (r n/2)).indicator (fun z => A n (point (r n) z)) x

theorem central_bound (h : ∀ n x, |x| ≤ r n/2 → |A n (point (r n) x)| ≤ M)
    (hM : 0 ≤ M) (n : ℕ) (x : ℝ) : |central A r n x| ≤ M := by
  unfold central
  by_cases hx : x ∈ Icc (-r n/2) (r n/2)
  · rw [indicator_of_mem hx]
    exact h n x (abs_le.mpr ⟨by simpa only [neg_div] using hx.1,hx.2⟩)
  rw [indicator_of_notMem hx,abs_zero]
  exact hM

theorem central_limit (hr : Tendsto r atTop atTop)
    (ha : ∀ n, Measurable (A n)) (hM : 0 ≤ M)
    (hb : ∀ n x, |x| ≤ r n/2 → |A n (point (r n) x)| ≤ M)
    (ht : ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 1) → Tendsto (fun n => A n (s n)) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ x, central A r n x * shape (r n) x) atTop (𝓝 (L*√π)) := by
  refine scaled_limit hr (fun n => ?_) (central_bound hb hM) (fun x => ?_)
  · exact ((ha n).comp (show Measurable (point (r n)) by unfold point; fun_prop)).indicator
      measurableSet_Icc
  apply (ht _ (point_limit hr x)).congr'
  filter_upwards [hr.eventually (eventually_ge_atTop (2*|x|))] with n hn
  have hx : x ∈ Icc (-r n/2) (r n/2) :=
    ⟨by linarith only [hn,neg_le_abs x],by linarith only [hn,le_abs_self x]⟩
  simp [central,hx]

end ModularTime.Gowdy.HistoryReader.Leakage
