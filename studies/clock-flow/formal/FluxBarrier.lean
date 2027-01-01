import ClockFlow.FluxReadouts

/-! Only twelve imbalances enter the quantitative bound. -/
noncomputable section
namespace ClockFlow.Flux

def row (D F : Box → Box → ℝ) (ε : ℝ) : Prop :=
  Fits D F ε P X Y ∧
  Fits D F ε Q (turn ∘ X) (turn ∘ Y) ∧
  Fits D F ε R (turn ∘ turn ∘ X) (turn ∘ turn ∘ Y)

theorem tested {D F : Box → Box → ℝ} {ε : ℝ}
    (h : ∀ P Q, Pair P Q → |D P Q - F P Q| ≤ ε) : row D F ε := by
  refine ⟨fun s => ⟨h _ _ (X_pair s),h _ _ (Y_pair s)⟩,?_,?_⟩
  · rw [← turn_P]
    exact fun s => ⟨h _ _ (turn_pair (X_pair s)),h _ _ (turn_pair (Y_pair s))⟩
  rw [← turn_Q,← turn_P]
  exact fun s => ⟨h _ _ (turn_pair (turn_pair (X_pair s))),
    h _ _ (turn_pair (turn_pair (Y_pair s)))⟩

theorem test_rotates {p : Three → ℝ} {A : Edge Three}
    {r d a j : ℝ} {B C G : Box} {U V : Bool → Box}
    (h : Test (weight p) (flux A) r d a j B C G U V) :
    Test (weight p) (flux A) r d a j (turn B) (turn C) (turn G)
      (turn ∘ U) (turn ∘ V) := by
  constructor
  · rw [turn_weight,h.center]
  · intro s; rw [Function.comp_apply,turn_weight,h.left]
  · intro s; rw [Function.comp_apply,turn_weight,h.right]
  · intro s; rw [Function.comp_apply,Function.comp_apply,← map_sub,h.compare,map_smul,map_sub]
  · intro s; rw [Function.comp_apply,turn_flux,h.up]
  intro s; rw [Function.comp_apply,turn_flux,h.down]

theorem restricted_bound {p : Three → ℝ} {A : Edge Three}
    {T : Response Box} {ε : ℝ} (b : ∀ i, 0 ≤ p i) (sk : Skew A)
    (fit : row (net (weight p) T) (flux A) ε) :
    |3/5 * offset p * current A| ≤ 2*mean p*ε := by
  have t : Test (weight p) (flux A) (mean p) (offset p) (3/5) (current A) P Q R X Y :=
    ⟨mass_center p,mass_left p,mass_right p,contrast,
      fun s => (sides sk s).1,fun s => (sides sk s).2⟩
  have u := test_rotates t
  rw [turn_P,turn_Q,turn_R] at u
  have v := test_rotates u
  rw [turn_Q,turn_R,turn_P] at v
  apply six t u v fit.1 fit.2.1 fit.2.2 <;>
    unfold offset mean <;> linarith only [b 0,b 1,b 2]

variable {I : Type*} [Fintype I]

def clipped (e : Three ↪ I) (F : Obs I → Obs I → ℝ) (B C : Box) :=
  F (lift e B) (lift e C)

theorem clipped_current (e : Three ↪ I) (A : Edge I) :
    clipped e (flux A) = flux (restrict e A) := by
  funext B C
  exact lift_flux e A B C

theorem clipped_net (e : Three ↪ I) (p : I → ℝ) (T : Response (Obs I)) :
    clipped e (net (weight p) T) = net (weight (p ∘ e)) (localResponse e T) := by
  funext B C
  exact net_local e p T B C

theorem finite_bound {p : I → ℝ} {A : Edge I}
    {T : Response (Obs I)} {ε : ℝ} (b : ∀ i, 0 ≤ p i) (sk : Skew A) (e : Three ↪ I)
    (fit : row (clipped e (net (weight p) T)) (clipped e (flux A)) ε) :
    |3/5 * offset (p ∘ e) * current (restrict e A)| ≤ 2*mean (p ∘ e)*ε := by
  rw [clipped_current,clipped_net] at fit
  exact restricted_bound (fun i => b (e i)) (fun i j => sk (e i) (e j)) fit

theorem agreement {p : I → ℝ} {A : Edge I}
    {T : Response (Obs I)} (b : ∀ i, 0 ≤ p i) (sk : Skew A) (e : Three ↪ I)
    (fit : ∀ B C, Pair B C → net (weight p) T B C = flux A B C) :
    p (e 0) = mean (p ∘ e) ∨ curl A (e 0) (e 1) (e 2) = 0 := by
  have z : row (clipped e (net (weight p) T)) (clipped e (flux A)) 0 := by
    apply tested
    intro B C h
    simp [clipped,fit _ _ (lift_pair e h)]
  have g := finite_bound b sk e z
  rw [mul_zero,abs_nonpos_iff] at g
  have m : Real.sqrt 3 / 9 ≠ 0 := by positivity
  simpa [offset,current,m,sub_eq_zero,restrict,curl,mul_eq_zero] using g

end ClockFlow.Flux
