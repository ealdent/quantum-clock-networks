import ClockFlow.DateWeighted

/-! Consequences for any measurement, including collective and
window-dependent ones, from finitely many measured correlations. -/
noncomputable section
namespace ClockFlow.DateGuess
open Finset
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S I J : Finset ℤ} {p : ℤ → ℝ} {v : ℤ → H} {W : ℝ}
    {A : ℤ → H →ₗ[ℂ] E}

theorem window (peaks : ∀ i ∈ I, Peaks v p i S) (tot : ∑ j ∈ S, (p j)^2 = W)
    (pos : 0 < W) (nonempty : I.Nonempty)
    (shrinks : ∀ i ∈ I, ∀ x, ‖A i x‖ ≤ ‖x‖)
    (budget : ∀ k ∈ J, ∑ i ∈ I, ‖A i (v k)‖^2 ≤ 1)
    (cover : ∀ i ∈ I, ∀ d ∈ S, i+d ∈ J) (size : J.card ≤ 2*I.card) :
    (∑ i ∈ I, ‖A i (v i)‖^2)/I.card ≤ 6/W := by
  have h := recover shrinks budget cover (fun i hi => approximate (peaks i hi) tot pos)
  rw [weight_total tot pos] at h
  have sz : (J.card:ℝ) ≤ 2*I.card := by exact_mod_cast size
  have hi : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr nonempty
  rw [div_le_iff₀ hi]
  apply h.trans
  field_simp
  linarith

def Unbounded (v : ℤ → H) (i : ℤ) : Prop :=
  ∀ B : ℝ, ∃ (S : Finset ℤ) (p : ℤ → ℝ),
    (∀ j ∈ S, 0 < j) ∧ Peaks v p i S ∧ B < ∑ j ∈ S, (p j)^2

theorem never_certify {i : ℤ} (h : Unbounded v i) (B : H →ₗ[ℂ] E)
    (contract : ∀ x, ‖B x‖ ≤ ‖x‖) (late : ∀ j, i < j → B (v j) = 0) : B (v i) = 0 := by
  apply no_click B v i contract late
  intro ε e
  obtain ⟨s,p,later,a,t⟩ := h (1/ε^2)
  let w := ∑ j ∈ s, (p j)^2
  have hw : 0 < w := lt_trans (by positivity) t
  refine ⟨s,weight p w,later,?_⟩
  apply (sq_lt_sq₀ (norm_nonneg _) e.le).mp
  apply (approximate a rfl hw).trans_lt
  rw [div_lt_iff₀ hw,mul_comm]
  exact (div_lt_iff₀ (by positivity : 0 < ε^2)).mp t

theorem all_clicks_zero (h : ∀ i, Unbounded v i)
    {C : ℤ → H →ₗ[ℂ] E} (contract : ∀ i x, ‖C i x‖ ≤ ‖x‖)
    (errorFree : ∀ i j, i < j → C i (v j) = 0) :
    ∀ i, C i (v i) = 0 := fun i => never_certify (h i) _ (contract i) (errorFree i)

end ClockFlow.DateGuess
