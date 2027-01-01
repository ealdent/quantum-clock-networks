import PeriodicJet
import JetVariation

/-!
# Spatial jets of jointly smooth periodic curves

Parameter-dependent differentiation preserves joint smoothness. The
derivative of each resulting curve is identified by periodic integration
by parts and faithfulness of the mean of a square.
-/

noncomputable section
namespace TorusSpace
open Contact
open scoped ContDiff

variable {F : ℝ → R} {f g : R}

/-- When both variations exist, their derivatives commute. -/
theorem Variation.d_unique (hf : Variation F f) (i : Fin 3)
    (hg : Variation (fun t => chart.d i (F t)) g) : g = chart.d i f := by
  have parts (a b : R) : avg (a * chart.d i b) = -avg (chart.d i a * b) := by
    have p := stokes i (a*b)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, map_add] at p
    exact eq_neg_of_add_eq_zero_left p
  have test (a : R) : avg (a * g) = avg (a * chart.d i f) := by
    have h₁ := ((Variation.const a).mul hg).average
    have h₂ := ((Variation.const (chart.d i a)).mul hf).average.neg
    simp only [zero_mul, zero_add, parts] at h₁ h₂
    rw [parts]
    exact h₁.unique h₂
  apply sub_eq_zero.mp
  apply avg_square
  rw [mul_sub, map_sub, test, sub_self]

/-- Joint smoothness at a point persists after a spatial derivative. -/
theorem contDiffAt_eval_d {x : Point}
    (h : ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (F y.1)) (0,x)) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (chart.d i (F y.1))) (0,x) := by
  let G := fun y : ℝ × Point => fun z : Point => eval z (F y.1)
  have hG : ContDiffAt ℝ ∞ (Function.uncurry G) (((0 : ℝ),x),x) := by
    exact h.comp (f := fun p : (ℝ × Point) × Point => (p.1.1,p.2))
      (((0 : ℝ),x),x) (by fun_prop)
  have hd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (G y) y.2) ((0 : ℝ),x) :=
    hG.fderiv (g := Prod.snd) contDiffAt_snd (by simp)
  exact hd.clm_apply (contDiffAt_const (c := axis i))

theorem contDiffAt_eval_partials {x : Point}
    (h : ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (F y.1)) (0,x))
    (is : List (Fin 3)) :
    ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (partials is (F y.1))) (0,x) := by
  induction is with
  | nil => exact h
  | cons i is ih => exact contDiffAt_eval_d (F := fun t => partials is (F t)) ih i

/-- Every finite spatial derivative has the corresponding first variation. -/
theorem Variation.jet_of_contDiffAt (hf : Variation F f)
    (h : ∀ x : Point, ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (F y.1)) (0,x)) :
    JetVariation F f := by
  intro is
  induction is with
  | nil => exact hf
  | cons i is ih =>
    obtain ⟨g, hg⟩ := exists_variation_of_contDiffAt (fun t => chart.d i (partials is (F t)))
      (fun x => contDiffAt_eval_partials (h x) (i :: is))
    rw [ih.d_unique i hg] at hg
    exact hg

theorem exists_jetVariation_of_contDiffAt (F : ℝ → R)
    (h : ∀ x : Point, ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (F y.1)) (0,x)) :
    ∃ f : R, JetVariation F f := by
  obtain ⟨f, hf⟩ := exists_variation_of_contDiffAt F h
  exact ⟨f, hf.jet_of_contDiffAt h⟩

theorem JetVariation.pointwise (hf : JetVariation F f) (is : List (Fin 3)) (x : Point) :
    HasDerivAt (fun t => eval x (partials is (F t))) (eval x (partials is f)) 0 :=
  (hf is).pointwise x

#print axioms Variation.d_unique
#print axioms contDiffAt_eval_d
#print axioms contDiffAt_eval_partials
#print axioms Variation.jet_of_contDiffAt
#print axioms exists_jetVariation_of_contDiffAt
#print axioms JetVariation.pointwise
end TorusSpace
