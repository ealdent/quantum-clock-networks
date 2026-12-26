import Formal.ClockInterveneBlend

/-! A complete noise and correlation tradeoff for the four conditional
two-bit distributions. Use one stationary joint input for every setting.
The distance to the product of its actual marginals is bounded by ε. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

theorem linked_delta (t : ℝ) (a b r s : Bool) :
    (count target a b r s).re - (count (linked t) a b r s).re =
      (1-t) * ((count target a b r s).re - (count blank a b r s).re) := by
  rw [linked_count,blank_count]
  simp [mul_re]
  ring

theorem linked_error {t : ℝ} (p : t ≤ 1) (a b : Bool) :
    radius target (linked t) a b = if a = b then (1-t)/4 else 0 := by
  calc
    _ = (1-t) * radius target blank a b := by
      simp only [radius,linked_delta,abs_mul,abs_of_nonneg (sub_nonneg.mpr p),
        ← mul_sum,mul_div_assoc]
    _ = _ := by rw [blank_radius]; split <;> ring

def Fits (ε d : ℝ) := ∃ ρ : Table Box, State ρ ∧ Invariant whole ρ ∧
  Link ρ ε ∧ ∀ a b, radius target ρ a b ≤ d

theorem frontier (ε d : ℝ) (h : 0 ≤ ε) (q : 0 ≤ d) :
    Fits ε d ↔ 1/4 ≤ ε + d := by
  constructor
  · rintro ⟨ρ,s,u,m,k⟩
    exact approximate_floor u m fun a b =>
      (event_to_table target ρ target_optimal.1 s a b).trans (k a b)
  intro k
  let t := min 1 (4*ε)
  have a : 0 ≤ t := le_min (by norm_num) (by positivity)
  have b : t ≤ 1 := min_le_left _ _
  have c : t ≤ 4*ε := min_le_right _ _
  have g : 1-4*d ≤ t := le_min (by linarith) (by linarith)
  obtain ⟨s,u,m⟩ := linked_valid a b
  refine ⟨linked t,s,u,fun F f => (m F f).trans (by linarith),?_⟩
  intro i j
  rw [linked_error b]
  split <;> linarith

theorem average_frontier (ε d : ℝ) (h : 0 ≤ ε) (q : 0 ≤ d) :
    (∃ ρ : Table Box, State ρ ∧ Invariant whole ρ ∧ Link ρ ε ∧
      average target ρ ≤ d) ↔ 1/4 ≤ ε + 2*d := by
  constructor
  · rintro ⟨ρ,s,u,m,k⟩
    have z := correlation_floor u m
    have l (a b : Bool) := event_to_table target ρ target_optimal.1 s a b
    have x := l false false
    have y := l true true
    rw [target_table] at x y
    norm_num at x y
    simp only [average,Fintype.sum_bool] at k
    unfold gap at z
    linarith [(abs_le.mp x).2,(abs_le.mp y).1,(abs_le.mp z).2,
      (abs_nonneg _).trans (l true false),(abs_nonneg _).trans (l false true)]
  intro k
  let t := min 1 (4*ε)
  have a : 0 ≤ t := le_min (by norm_num) (by positivity)
  have b : t ≤ 1 := min_le_left _ _
  have c : t ≤ 4*ε := min_le_right _ _
  have g : 1-8*d ≤ t := le_min (by linarith) (by linarith)
  obtain ⟨s,u,m⟩ := linked_valid a b
  refine ⟨linked t,s,u,fun F f => (m F f).trans (by linarith),?_⟩
  norm_num [average,Fintype.sum_bool,linked_error b]
  linarith

end ClockNetwork.Intervene.PairTest
