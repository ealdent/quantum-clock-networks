import Formal.RingJoint

/-!
Arbitrary measurable joint observations. The outer integral first
samples the phases, the inner one the reported outcome. Nonnegative
normalized densities and the unit cosine bound justify the interchange
of these two integrals. The event formula connects this presentation
to a POVM given only as a matrix measure.
-/
noncomputable section
namespace RingPOVM
open RingJoint RingCap RingObservation RingGram RingRun RingForest RingScore RingImplementation
open RingCosine RingHaar RingFourier RingRadon Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type} [Fintype E]
    (R : RingHaar.Ring E) {μ : Measure Ω} {F : Ω → Entries (Finset E)}
    {U : Ω → Report E}

def chance (z : E → Circle) (A : Entries (Finset E)) :=
  power R z A / 2 ^ Fintype.card E

def score (μ : Measure Ω) (F : Ω → Entries (Finset E)) (U : Ω → Report E) (i : E) :=
  ∫ z, ∫ x, chance R z (F x) * cosine R ((U x).value i) i z ∂μ ∂prior E

theorem event (Q : PositiveMeasure Ω (Finset E)) {s : Set Ω}
    (hs : MeasurableSet s) (z : E → Circle) :
    (∫ x in s, chance R z (RingDensity.safe Q x) ∂Q.law) = chance R z (entries (Q.value s)) := by
  obtain ⟨L,d⟩ := power_linear R z
  simp only [chance,integral_div,d]
  rw [L.integral_comp_comm (RingDensity.integrable Q).integrableOn,RingDensity.recover Q hs]

theorem measurable (m : Measurable F) :
    Measurable (fun a : (E → Circle) × Ω => chance R a.1 (F a.2)) :=
  ((RingJoint.continuous R).measurable.comp
    (measurable_fst.prodMk (m.comp measurable_snd))).div_const _

variable [DecidableEq E]

structure Complete (μ : Measure Ω) (F : Ω → Entries (Finset E)) : Prop where
  meas : Measurable F
  integrable : Integrable F μ
  psd : ∀ x, (Matrix.of (F x)).PosSemidef
  total : (∫ x, F x ∂μ) = entries 1

theorem normalized (h : Complete μ F) (z : E → Circle) :
    (∫ x, chance R z (F x) ∂μ) = 1 := by
  obtain ⟨L,d⟩ := power_linear R z
  simp only [chance,integral_div,d]
  rw [L.integral_comp_comm h.integrable,h.total,← d,power_one,div_self (by positivity)]

variable [SFinite μ]
theorem product (h : Complete μ F) :
    Integrable (fun a : (E → Circle) × Ω => chance R a.1 (F a.2)) ((prior E).prod μ) := by
  apply (integrable_prod_iff (measurable R h.meas).aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro z
    obtain ⟨L,d⟩ := power_linear R z
    simp only [chance,d]
    exact (L.integrable_comp h.integrable).div_const _
  · have n (z : E → Circle) (x : Ω) : ‖chance R z (F x)‖ = chance R z (F x) :=
      Real.norm_of_nonneg (div_nonneg (nonnegative R (h.psd x) z) (by positivity))
    simp only [n,normalized R h]
    exact integrable_const _

theorem integrable (h : Complete μ F) (i : E) (m : Measurable fun x => (U x).value i) :
    Integrable (Function.uncurry fun z x =>
      chance R z (F x) * cosine R ((U x).value i) i z) ((prior E).prod μ) := by
  have c : Continuous (fun a : (E → Circle) × ℂ => cosine R a.2 i a.1) := by
    unfold cosine edge
    fun_prop
  have f := c.measurable.comp (measurable_fst.prodMk (m.comp measurable_snd))
  apply (product R h).mono ((measurable R h.meas).mul f).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  rintro ⟨z,x⟩
  have le : ‖cosine R ((U x).value i) i z‖ ≤ 1 := by
    unfold cosine
    exact (Complex.abs_re_le_norm _).trans
      (by rw [RCLike.norm_conj,norm_mul,(U x).unit,Circle.norm_coe,one_mul])
  simp only [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) le

theorem exchange (h : Complete μ F) (i : E) (m : Measurable fun x => (U x).value i) :
    score R μ F U i = ∫ x, ∫ z, chance R z (F x) * cosine R ((U x).value i) i z ∂prior E ∂μ :=
  integral_integral_swap (integrable R h i m)

theorem bound [Nonempty E] (many : 2 ≤ Fintype.card E) (h : Complete μ F)
    (i : E) (m : Measurable fun x => (U x).value i) :
    score R μ F U i ≤ optimum (Fintype.card E) := by
  rw [exchange R h i m]
  obtain ⟨L,d⟩ := budget_linear i
  have b := integral_mono ((integrable R h i m).integral_prod_right) (L.integrable_comp h.integrable)
    (by
      intro x
      simp only [Function.uncurry,chance,div_mul_eq_mul_div,integral_div,← d]
      exact fixed R (h.psd x) (U x) i)
  rw [L.integral_comp_comm h.integrable,h.total,← d] at b
  exact b.trans_eq (congrFun (RingCap.root many) i)

theorem matrix_measure [Nonempty E] (many : 2 ≤ Fintype.card E)
    (Q : PositiveMeasure Ω (Finset E)) (all : Q.value Set.univ = 1)
    (i : E) (m : Measurable fun x => (U x).value i) :
    score R Q.law (RingDensity.safe Q) U i ≤ optimum (Fintype.card E) :=
  bound R many ⟨RingDensity.measurable Q,RingDensity.integrable Q,RingDensity.positive Q,
    (RingDensity.total Q).trans (congrArg entries all)⟩ i m

theorem finite [Fintype Ω] [MeasurableSingletonClass Ω] (b : Ω → Finset E → ℂ)
    (ok : ∑ j, pureBlock (b j) = 1) (U : Ω → Report E) :
    score R Measure.count (fun j => entries (pureBlock (b j))) U = ∑ j, contribution R (b j) (U j) := by
  let f j := entries (pureBlock (b j))
  have h : Complete Measure.count f := by
    refine ⟨measurable_of_finite _,integrable_count_iff.mpr (hasSum_fintype _).summable,
      fun j => ?_,?_⟩
    · change (pureBlock (b j)).PosSemidef
      rw [pure_gram]
      exact posSemidef_conjTranspose_mul_self _
    rw [integral_count]
    funext s t
    simp only [f,Finset.sum_apply,entries,← Matrix.sum_apply,ok]
  funext i
  rw [exchange R h i (measurable_of_finite _),integral_count,Finset.sum_apply]
  simp only [f,chance,power_pure,contribution,div_mul_eq_mul_div,integral_div]

end RingPOVM
