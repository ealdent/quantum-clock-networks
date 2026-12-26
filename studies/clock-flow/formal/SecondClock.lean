import ClockFlow.TwinClock

/-! Distinguishing second clocks by interval tests and shell masses. -/
noncomputable section
namespace ClockFlow.SecondClock
open Finset Wedge

variable {a b c : ℝ}

def special (d x : ℝ) := x / (1 + d*x)

theorem exchange (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : ℝ) (hx : 0 ≤ x) :
    let r := 1 + c*a*b
    a + special (c*b) x = special (c*b/r) (a*r + r^2*x) := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  unfold special
  field_simp
  unfold r
  ring

theorem endpoints (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < special (c*b) a ∧ special (c*b) a < a ∧
    special (c*b) a < 1/(c*b) ∧ 1/(c*b) < a+1/(c*b) ∧
    (1/(c*b) ≤ a ↔ 1 ≤ c*a*b) := by
  have h : 0 < c*b := by positivity
  unfold special
  refine ⟨by positivity, ?_, ?_, by linarith, ?_⟩
  · exact div_lt_self ha (by simpa using mul_pos h ha)
  · rw [div_lt_div_iff₀ (by positivity) h]
    linarith
  · rw [div_le_iff₀ h]
    ring_nf

theorem threshold {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (test : ∀ a b : ℝ, 0 < a → 0 < b → (1 ≤ p*a*b ↔ 1 ≤ q*a*b)) : p = q := by
  have f (d e : ℝ) (hd : 0 < d)
      (g : 1 ≤ d*1*(1/d) → 1 ≤ e*1*(1/d)) : d ≤ e := by
    have k := g (by simp [hd.ne'])
    rw [mul_one, ← div_eq_mul_one_div, le_div_iff₀ hd,one_mul] at k
    exact k
  exact le_antisymm (f p q hp (test 1 _ one_pos (by positivity)).mp)
    (f q p hq (test 1 _ one_pos (by positivity)).mpr)

theorem sector {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (h : ∀ i ∈ s, 0 < p i) (k : ∀ i ∈ s, 1 ≤ p i*q i) :
    (s.card : ℝ) ≤ duration (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  have n (i) (hi : i ∈ s) : 0 ≤ q i :=
    nonneg_of_mul_nonneg_right (by linarith [k i hi] : 0 ≤ p i*q i) (h i hi)
  refine le_trans ?_ (broken (fun i hi => (h i hi).le) n)
  calc
    (s.card : ℝ) = ∑ _i ∈ s, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      exact Real.one_le_sqrt.mpr (k i hi)

theorem below_four {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (h : ∀ i ∈ s, 0 < p i) (k : ∀ i ∈ s, 1 ≤ p i*q i)
    (m : 2 * duration (∑ i ∈ s, p i) (∑ i ∈ s, q i) < 4) : s.card < 2 := by
  have j : (s.card : ℝ) < 2 := by linarith [sector s p q h k]
  exact_mod_cast j

end ClockFlow.SecondClock
