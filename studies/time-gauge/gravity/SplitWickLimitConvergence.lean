import SplitWickLimitMatrix

/-! # From classical convergence on real waves to matrix-element convergence -/
noncomputable section
namespace ADM.SplitWick.Wave
open Grid MvPolynomial Filter Topology
set_option maxHeartbeats 800000

variable {α I : ℕ → Type} {β κ : Type} [∀ j, DecidableEq (α j)]
  [DecidableEq β] [DecidableEq κ] [Finite κ]
  (F : ∀ j, Frame (α j) β) (s : ℝ) (hs : ∀ᶠ j in atTop, (F j).s = s)
  (J : ∀ j, Finset (I j)) (d : ∀ j, I j → ℂ) (l : ∀ j, I j → List (Label (α j) κ))
  (D : ℕ) (hD : ∀ j, ∀ i ∈ J j, (l j i).length ≤ D)
  (T : Finset β) (hT : ∀ᶠ j in atTop, T ⊆ (F j).modes)

include hs hD hT in
/-- Real convergence on the fixed external span suffices. No degree or
polynomial representation assumption is imposed on the limit function. -/
theorem matrix_limit (f : (Label (↥T) κ → ℝ) → ℂ)
    (hf : ∀ q, Tendsto (fun j => value (J j) (d j) (l j) ((F j).samples T q))
      atTop (𝓝 (f q))) :
    ∃ P : MvPolynomial (Label (↥T) κ) ℂ, P.totalDegree ≤ D ∧
      (∀ q, realValue q P = f q) ∧
      ∀ n m : (β × κ) →₀ ℕ, Covers T n → Covers T m →
        Tendsto (fun j => gram (basis n) ((F j).quantum (J j) (d j) (l j) (basis m)))
          atTop (𝓝 (extract s T n m P)) := by
  let p : ℕ → Space (Label (↥T) κ) D := fun j =>
    ⟨(F j).classicalSum T (J j) (d j) (l j),
      (mem_restrictTotalDegree _ _ _).mpr ((F j).degree T _ _ _ D (hD j))⟩
  have hr (q : Label (↥T) κ → ℝ) :
      Tendsto (fun j => observe D q (p j)) atTop (𝓝 (f q)) := by
    refine (hf q).congr' (Eventually.of_forall fun j => ?_)
    exact ((F j).sample_sum T (J j) (d j) (l j) q).symm
  obtain ⟨P,hP,hlim⟩ := bounded_limit p f hr
  refine ⟨P.val,(mem_restrictTotalDegree _ _ _).mp P.property,hP,?_⟩
  intro n m hn hm
  let φ := (extract s T n m).comp (restrictTotalDegree (Label (↥T) κ) ℂ D).subtype
  refine (hlim φ).congr' ?_
  filter_upwards [hs,hT] with j hj hk
  rw [(F j).matrix T hk _ _ _ n m hn hm,hj]
  rfl

include hs hD hT in
theorem matrix_limit_to (P : MvPolynomial (Label (↥T) κ) ℂ)
    (hf : ∀ q, Tendsto (fun j => value (J j) (d j) (l j) ((F j).samples T q))
      atTop (𝓝 (realValue q P)))
    (n m : (β × κ) →₀ ℕ) (hn : Covers T n) (hm : Covers T m) :
    Tendsto (fun j => gram (basis n) ((F j).quantum (J j) (d j) (l j) (basis m)))
      atTop (𝓝 (extract s T n m P)) := by
  obtain ⟨R,_,hr,hlim⟩ := matrix_limit F s hs J d l D hD T hT _ hf
  rw [←real_ext hr]
  exact hlim n m hn hm

#print axioms matrix_limit
#print axioms matrix_limit_to
end ADM.SplitWick.Wave
