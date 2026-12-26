import ClockFlow.FluxMixer
import ClockFlow.FluxBarrier

/-! Sharpness of the six-setting error bound among physical
channels whenever the proposed perturbation fits the row budgets. -/
noncomputable section
namespace ClockFlow.Flux
open Finset
variable {I : Type*} {A : Edge I}

def scale (t : ℝ) (A : Edge I) : Edge I := fun i j => t*A i j

theorem scaled_skew (h : Skew A) (t : ℝ) : Skew (scale t A) := by
  intro i j
  simp only [scale,h i j,mul_neg]

theorem scaled_flux [Fintype I] (t : ℝ) (A : Edge I) (B C : Obs I) :
    flux (scale t A) B C = t * flux A B C := by
  simp only [flux,scale,mul_sum,mul_assoc]

theorem scaled_current (t : ℝ) (A : Edge Three) :
    current (scale t A) = t*current A := by
  simp only [current,scale,curl]
  ring

theorem fit_mixer {p : Three → ℝ} {G : Edge Three} (sk : Skew G)
    {D : Box → Box → ℝ}
    (law : ∀ B C, Pair B C → D B C = (weight p B + weight p C) * flux G B C) :
    row D (flux (scale (2*mean p) G)) |3/5 * offset p * current G| := by
  let F := flux (scale (2*mean p) G)
  have same (B C : Box) (h : Pair B C) : D (turn B) (turn C) = D B C := by
    rw [law _ _ (turn_pair h),turn_weight,turn_weight,turn_flux,law _ _ h]
  have f : Fits D F |3/5 * offset p * current G| P X Y := by
    intro s
    unfold F
    rw [law _ _ (X_pair s),law _ _ (Y_pair s),scaled_flux,scaled_flux,mass_center,
      mass_left,mass_right,(sides sk s).1,(sides sk s).2]
    cases s <;> simp only [load,Bool.false_eq_true,if_false,if_true]
    · constructor
      · apply le_of_eq
        rw [← abs_neg (3/5 * offset p * current G)]
        congr 1
        ring
      apply le_of_eq
      congr 1
      ring
    constructor
    · apply le_of_eq
      congr 1
      ring
    apply le_of_eq
    rw [← abs_neg (3/5 * offset p * current G)]
    congr 1
    ring
  have g : Fits D F |3/5 * offset p * current G| Q (turn ∘ X) (turn ∘ Y) := by
    intro s
    rw [← turn_P,Function.comp_apply,Function.comp_apply,same _ _ (X_pair s),
      same _ _ (Y_pair s)]
    unfold F
    rw [turn_flux,turn_flux]
    exact f s
  refine ⟨f,g,?_⟩
  intro s
  rw [← turn_Q,← turn_P]
  simp only [Function.comp_apply,same _ _ (turn_pair (X_pair s)),
    same _ _ (turn_pair (Y_pair s)),turn_flux,same _ _ (X_pair s),same _ _ (Y_pair s)]
  exact f s

variable [Fintype I] [DecidableEq I] {p : I → ℝ}

theorem optimum (e : Three ↪ I) (h : Skew A) (b : Budget p A) (unit : ∑ i, p i = 1)
    (m : 0 < mean (p ∘ e)) :
    let r := mean (p ∘ e)
    let cost := |3/5 * offset (p ∘ e) * current (restrict e A)|
    let goal := clipped e (flux (scale (2*r) A))
    (∃ Φ, Physical Φ ∧ row (clipped e (net (weight p) (observe Φ))) goal cost) ∧
    (∀ T : Response (Obs I), ∀ ε, row (clipped e (net (weight p) T)) goal ε → cost ≤ ε) := by
  intro r cost goal
  constructor
  · refine ⟨act (mixer p A),mixer_physical h b unit,?_⟩
    unfold goal
    rw [clipped_current]
    apply fit_mixer (p := p ∘ e) (G := restrict e A) (fun i j => h (e i) (e j))
    intro B C t
    rw [clipped,mixer_net p h (lift_ray e t.1) (lift_ray e t.2.1),
      lift_weight,lift_weight,lift_flux]
  intro T ε z
  have t := finite_bound b.nonneg (scaled_skew h (2*r)) e z
  change |3/5 * offset (p ∘ e) * current (scale (2*r) (restrict e A))| ≤ 2*r*ε at t
  rw [scaled_current,show 3/5 * offset (p ∘ e) * (2*r * current (restrict e A)) =
    2*r * (3/5 * offset (p ∘ e) * current (restrict e A)) by ring,abs_mul,
    abs_of_pos (show 0 < 2*r by unfold r; positivity)] at t
  exact le_of_mul_le_mul_left t (by unfold r; positivity)

end ClockFlow.Flux
