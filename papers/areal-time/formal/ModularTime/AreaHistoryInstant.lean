import ModularTime.AreaHistoryRemainder

/-! Exact slope π/128 for the two equally likely instantaneous
readings 1 and 1+h, given high-mode bounds and smooth low modes.
The analytic input comes from the transported Bessel frame. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Real Cov Filter
open scoped Topology
set_option maxHeartbeats 1250000

def amp (h : ℝ) := 1/(64*(1+h)^3)

def Inst (L h j P : ℝ) : Prop :=
  (0 ≤ P ∧ j^6*P ≤ L*h^2 ∧ j^2 ≤ L) ∨
  ∃ r s x y : ℝ, P = (polar r x).price (polar s y) ∧
    0 ≤ r ∧ 0 ≤ s ∧ r+s ≤ 1 ∧ j^3*r ≤ L ∧ j^3*s ≤ L ∧
    |j^3*(r-s)| ≤ L*h ∧ |j^3*r*(j^3*s)-amp h| ≤ L/j^2 ∧
    |x-y-j*h| ≤ L*h/j

def rem (L : ℝ) := 2*L + err L + (4+err L)^2

theorem inst_error {L h j P : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hj : 1 ≤ j) (hc : Inst L h j P) :
    |j^6*P-amp h*sin (j*h)^2| ≤ rem L*h^2 := by
  have h0 : 0 < j := one_pos.trans_le hj
  have hr : 0 ≤ err L := by unfold err; positivity
  have hk : amp h ≤ 1 := by
    unfold amp
    rw [div_le_one (by positivity)]
    linarith only [one_le_pow₀ (n:=3) (by linarith : 1 ≤ 1+h)]
  unfold rem
  rcases hc with ⟨hp,hp',hj'⟩|⟨r,s,x,y,rfl,hr',hs,hu',h1,h2,h3,h4,h5⟩
  · have hl := mul_le_of_le_one_left (sq_nonneg (sin (j*h))) hk
    have h6 : 0 ≤ amp h := by unfold amp; positivity
    have h7 : amp h*sin (j*h)^2 ≤ L*h^2 := by
      linarith only [hl,Real.sin_sq_le_sq (x:=j*h),mul_le_mul_of_nonneg_right hj' (sq_nonneg h)]
    rw [abs_le]
    constructor <;> linarith only [hp',h7,mul_nonneg (by positivity : 0 ≤ j^6) hp,
      mul_nonneg h6 (sq_nonneg (sin (j*h))),mul_nonneg hL (sq_nonneg h),
      mul_nonneg hr (sq_nonneg h),mul_nonneg (sq_nonneg (4+err L)) (sq_nonneg h)]
  · have ha : j^2 ≤ j^3 := pow_le_pow_right₀ hj (by omega)
    have h6 := polar_error hL hh hj (by positivity : 0 < j^3) hr' hs h1 h2 hu' h3 h4 h5
    have h7 := price_error (price_nonneg (polar_ground r x) (polar_ground s y))
      (price_eq (polar_ground r x) (polar_ground s y)) hr zero_le_one hk hh hu hj ha h6
    rw [← pow_mul] at h7
    change |j^6*(polar r x).price (polar s y) - amp h*sin (j*h)^2| ≤ _ at h7
    exact h7.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h))

theorem instant_limit {L : ℝ} (hL : 0 ≤ L) (P : ℝ → ℕ → ℝ)
    (hc : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n → Inst L h n (P h n)) :
    Tendsto (fun h => (∑' n : ℕ, (n:ℝ)^4*P h n)/h) (𝓝[>] 0) (𝓝 (π/128)) := by
  apply equal_instants (C:=rem L) (fun h n => (n:ℝ)^4*P h n)
  filter_upwards [hc,eventually_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))] with h hh hp hu
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [ansatz]
  have h0 : 0 < h := hp
  have hj : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := inst_error hL h0.le hu.le hj (hh n hn)
  have he : (n:ℝ)^4*P h n - ansatz h (1/(128*(1+h)^3)) n =
      ((n:ℝ)^6*P h n - amp h*sin (n*h)^2)/(n:ℝ)^2 := by
    unfold amp ansatz
    field_simp
    ring
  rw [he,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact (div_le_div_of_nonneg_right hs (sq_nonneg _)).trans_eq (by ring)

end ModularTime.Gowdy.History
