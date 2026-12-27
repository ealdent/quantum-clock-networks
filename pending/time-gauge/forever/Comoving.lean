import Bracket
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/- The expanding part a of the state moves with the root B of 1 + K. A quantity A
   that moves with Schrödinger's equation for the energy K/2 is carried along with it, up
   to a small rest. -/
namespace Comoving
open Filter Topology Complex Bracket

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The equation for one part of the state: i a' = ω B a + i f with B² = 1 + K. The other part adds f.
    For the growing part ω is positive, for the shrinking part it is negative. -/
structure Moves (a f : ℝ → F) (B K : ℝ → F →L[ℂ] F) (ω : ℝ → ℝ) (s₀ : ℝ) : Prop where
  rate : ∀ s, s₀ ≤ s → HasDerivWithinAt a (-((I * ω s) • B s (a s)) + f s) (Set.Ici s₀) s
  root : ∀ s, s₀ ≤ s → B s * B s = 1 + K s
  near : ∀ s, s₀ ≤ s → ‖B s - 1‖ ≤ 1 / 2
  symm : ∀ s, s₀ ≤ s → ∀ x y, inner ℂ (B s x) y = inner ℂ x (B s y)

/-- A quantity that moves with Schrödinger's equation for the energy K/2. -/
structure Along (A K : ℝ → F →L[ℂ] F) (ω : ℝ → ℝ) (s₀ : ℝ) : Prop where
  rate : ∀ s, s₀ ≤ s → HasDerivWithinAt A ((I * ω s / 2) • br (A s) (K s)) (Set.Ici s₀) s

theorem Moves.cont {a f : ℝ → F} {B K : ℝ → F →L[ℂ] F} {ω : ℝ → ℝ} {s₀ : ℝ} (m : Moves a f B K ω s₀) : ContinuousOn a (Set.Ici s₀) := fun s hs => (m.rate s hs).continuousWithinAt
theorem Along.cont {A K : ℝ → F →L[ℂ] F} {ω : ℝ → ℝ} {s₀ : ℝ} (c : Along A K ω s₀) : ContinuousOn A (Set.Ici s₀) := fun s hs => (c.rate s hs).continuousWithinAt
theorem Moves.later {a f : ℝ → F} {B K : ℝ → F →L[ℂ] F} {ω : ℝ → ℝ} {s₀ s₁ : ℝ} (m : Moves a f B K ω s₀) (h : s₀ ≤ s₁) : Moves a f B K ω s₁ :=
  ⟨fun s hs => (m.rate s (h.trans hs)).mono (Set.Ici_subset_Ici.mpr h), fun s hs => m.root s (h.trans hs), fun s hs => m.near s (h.trans hs), fun s hs => m.symm s (h.trans hs)⟩
theorem Along.later {A K : ℝ → F →L[ℂ] F} {ω : ℝ → ℝ} {s₀ s₁ : ℝ} (c : Along A K ω s₀) (h : s₀ ≤ s₁) : Along A K ω s₁ :=
  ⟨fun s hs => (c.rate s (h.trans hs)).mono (Set.Ici_subset_Ici.mpr h)⟩

/-- **A state that moves with B grows only by what is added to it.** -/
theorem grows {g r : ℝ → F} {B : ℝ → F →L[ℂ] F} {ω ρ R : ℝ → ℝ} {s₀ t : ℝ} (st : s₀ ≤ t)
    (cg : ContinuousOn g (Set.Icc s₀ t)) (dg : ∀ s ∈ Set.Ico s₀ t, HasDerivWithinAt g (-((I * ω s) • B s (g s)) + r s) (Set.Ici s) s)
    (sy : ∀ s ∈ Set.Ico s₀ t, ∀ x y, inner ℂ (B s x) y = inner ℂ x (B s y)) (hr : ∀ s ∈ Set.Ico s₀ t, ‖r s‖ ≤ ρ s)
    (cR : ContinuousOn R (Set.Icc s₀ t)) (dR : ∀ s ∈ Set.Ico s₀ t, HasDerivWithinAt R (ρ s) (Set.Ici s) s) :
    ‖g t‖ ≤ ‖g s₀‖ + (R t - R s₀) := by
  have key : ∀ ε : ℝ, 0 < ε → ‖g t‖ ≤ ‖g s₀‖ + ε + (R t - R s₀) := fun ε ε0 => by
    have pos : ∀ s, 0 < ‖g s‖ ^ 2 + ε ^ 2 := fun s => by positivity
    have sq : ∀ s, Real.sqrt (‖g s‖ ^ 2 + ε ^ 2) ^ 2 = ‖g s‖ ^ 2 + ε ^ 2 := fun s => Real.sq_sqrt (pos s).le
    have le : ∀ s, ‖g s‖ ≤ Real.sqrt (‖g s‖ ^ 2 + ε ^ 2) := fun s => Real.le_sqrt_of_sq_le (by nlinarith)
    have d : ∀ s ∈ Set.Ico s₀ t, HasDerivWithinAt (fun s => Real.sqrt (‖g s‖ ^ 2 + ε ^ 2)) (2 * (inner ℂ (g s) (r s)).re / (2 * Real.sqrt (‖g s‖ ^ 2 + ε ^ 2))) (Set.Ici s) s := fun s hs => by
      have h1 := (dg s hs).inner ℂ (dg s hs)
      have h2 := (reCLM.hasFDerivAt (x := inner ℂ (g s) (g s))).comp_hasDerivWithinAt s h1
      have h3 : HasDerivWithinAt (fun s => ‖g s‖ ^ 2 + ε ^ 2) (2 * (inner ℂ (g s) (r s)).re) (Set.Ici s) s := by
        have e : (fun s => ‖g s‖ ^ 2 + ε ^ 2) = fun s => (reCLM ∘ fun s => inner ℂ (g s) (g s)) s + ε ^ 2 := by
          funext s; simp only [Function.comp_apply, reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast
        rw [e]
        refine (h2.add_const (ε ^ 2)).congr_deriv ?_
        have s1 : (inner ℂ (g s) (B s (g s))).im = 0 := by
          have := congrArg im (inner_conj_symm (𝕜 := ℂ) (g s) (B s (g s)))
          rw [sy s hs, conj_im] at this; linarith
        have s2 : (inner ℂ (r s) (g s)).re = (inner ℂ (g s) (r s)).re := inner_re_symm (𝕜 := ℂ) _ _
        have s3 : inner ℂ (B s (g s)) (g s) = inner ℂ (g s) (B s (g s)) := sy s hs _ _
        simp only [reCLM_apply, inner_add_right, inner_add_left, inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, s3, add_re, neg_re, mul_re, mul_im, s1, map_mul, conj_I, conj_ofReal, s2, neg_im, I_re, I_im, ofReal_re, ofReal_im]
        ring
      exact h3.sqrt (pos s).ne'
    have := image_le_of_deriv_right_le_deriv_boundary (f := fun s => Real.sqrt (‖g s‖ ^ 2 + ε ^ 2)) (B := fun s => Real.sqrt (‖g s₀‖ ^ 2 + ε ^ 2) + (R s - R s₀)) (B' := ρ)
      (((cg.norm.pow 2).add continuousOn_const).sqrt) d (by simp) (continuousOn_const.add (cR.sub continuousOn_const))
      (fun s hs => ((dR s hs).sub_const (R s₀)).const_add _) (fun s hs => by
        have p : 0 < Real.sqrt (‖g s‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (pos s)
        rw [mul_div_mul_left _ _ two_ne_zero, div_le_iff₀ p]
        have c : (inner ℂ (g s) (r s)).re ≤ ‖g s‖ * ‖r s‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        have r0 : 0 ≤ ρ s := (norm_nonneg _).trans (hr s hs)
        calc _ ≤ ‖g s‖ * ‖r s‖ := c
          _ ≤ Real.sqrt (‖g s‖ ^ 2 + ε ^ 2) * ρ s := mul_le_mul (le s) (hr s hs) (norm_nonneg _) p.le
          _ = _ := mul_comm _ _) (Set.right_mem_Icc.mpr st)
    have b : Real.sqrt (‖g s₀‖ ^ 2 + ε ^ 2) ≤ ‖g s₀‖ + ε := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (g s₀)]⟩
    exact (le t).trans (this.trans (by linarith))
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  have := key ε ε0; linarith

variable {a f : ℝ → F} {A B K : ℝ → F →L[ℂ] F} {ω : ℝ → ℝ} {s₀ : ℝ}

/-- What is left over when A is carried along with the state. -/
noncomputable def rest (A B K : ℝ → F →L[ℂ] F) (ω : ℝ → ℝ) (a : ℝ → F) (s : ℝ) : F := -((I * ω s) • (br (A s) (B s) - (1 / 2 : ℂ) • br (A s) (K s)) (a s))

/-- **A quantity carried along.** A applied to the state moves as the state does, up to the rest and
    to what the other part adds. -/
theorem carried (m : Moves a f B K ω s₀) (c : Along A K ω s₀) {s : ℝ} (hs : s₀ ≤ s) :
    HasDerivWithinAt (fun s => A s (a s)) (-((I * ω s) • B s (A s (a s))) + (rest A B K ω a s + A s (f s))) (Set.Ici s₀) s := by
  have h1 := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (c.rate s hs)
  have h2 := h1.clm_apply (m.rate s hs)
  refine h2.congr_deriv ?_
  change ((I * ω s / 2) • br (A s) (K s)) (a s) + A s (-((I * ω s) • B s (a s)) + f s) = _
  have e1 : br (A s) (B s) (a s) = A s (B s (a s)) - B s (A s (a s)) := rfl
  simp only [rest, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, e1, map_add, map_neg, map_smul]
  module

theorem rest_le (m : Moves a f B K ω s₀) {s : ℝ} (hs : s₀ ≤ s) :
    ‖rest A B K ω a s‖ ≤ |ω s| * (‖br (A s) (K s)‖ * ‖K s (a s)‖ + 1 / 2 * ‖br (K s) (br (A s) (K s))‖ * ‖a s‖) := by
  unfold rest
  rw [norm_neg, norm_smul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (bound (m.near s hs) (m.root s hs) (a s)) (abs_nonneg _)

/-- **The mean of a quantity carried along** changes only by the rest and by what the other part adds. -/
theorem mean_rate (m : Moves a f B K ω s₀) (c : Along A K ω s₀) {s : ℝ} (hs : s₀ ≤ s) :
    HasDerivWithinAt (fun s => inner ℂ (a s) (A s (a s))) (inner ℂ (f s) (A s (a s)) + inner ℂ (a s) (rest A B K ω a s + A s (f s))) (Set.Ici s₀) s := by
  refine ((m.rate s hs).inner ℂ (carried m c hs)).congr_deriv ?_
  have h := m.symm s hs (a s) (A s (a s))
  simp only [inner_add_right, inner_add_left, inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, h, map_mul, conj_I, conj_ofReal]
  ring

#print axioms grows
#print axioms carried
#print axioms rest_le
#print axioms mean_rate
end Comoving
