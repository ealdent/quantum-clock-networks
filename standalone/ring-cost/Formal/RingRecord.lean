import Formal.RingMass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
A classical history law includes the hidden phases. A finite prefix
is recorded by an observable sigma-algebra. At a terminal prefix the
law has a single visible record and the unnormalized phase marginal
given by the actual local effects. An instrument step integrates the
child laws. Neither the report nor an attainable score is assumed.
-/
noncomputable section
namespace RingRecord
open MeasureTheory ProbabilityTheory RingMemory RingObservation RingForest
open RingHaar RingCosine RingBorn RingEncoding RingImplementation
open scoped ProbabilityTheory ComplexConjugate

structure View (Ω : Type) where
  sets : MeasurableSpace Ω

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {E K J : Type} [Fintype E] [DecidableEq E]
    [Fintype K] [Fintype J] (e : Basis E J K) (R : RingHaar.Ring E)
    (Z : Ω → E → Circle) (visible : View Ω)

def reads (visible : View Ω) (U : Ω → Report E) :=
  ∀ i, Measurable[visible.sets] fun w => (U w).value i

def sample (U : Ω → Report E) (w : Ω) (i : E) := cosine R ((U w).value i) i (Z w)
def score (μ : Measure Ω) (U : Ω → Report E) := ∫ w, sample R Z U w ∂μ

omit [Fintype E] [DecidableEq E] mΩ in
theorem bounded (U : Ω → Report E) (w : Ω) (i : E) : ‖sample R Z U w i‖ ≤ 1 := by
  rw [sample,cosine,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Complex.norm_conj,norm_mul,(U w).unit,Circle.norm_coe,one_mul]

omit [DecidableEq E] in
theorem integrable {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → Report E}
    (z : Measurable Z) (u : reads ⟨mΩ⟩ U) : Integrable (sample R Z U) μ := by
  apply integrable_pi_iff.mpr
  intro i
  apply (integrable_const (1:ℝ)).mono' _ (Filter.Eventually.of_forall fun w => bounded R Z U w i)
  have m : Continuous (fun p : ℂ × (E → Circle) => cosine R p.1 i p.2) := by
    unfold cosine edge
    fun_prop
  exact (m.measurable.comp ((u i).prodMk z)).aestronglyMeasurable

/-- All observable events have fixed truth values at one prefix.
    On the full history space the hidden phase can still vary. -/
def OneRecord (μ : Measure Ω) (w : Ω) :=
  ∀ s : Set Ω, MeasurableSet[visible.sets] s → ∀ᵐ v ∂μ, v ∈ s ↔ w ∈ s

def Marginal (μ : Measure Ω) (A : Lab E K) :=
  ∀ f : (E → Circle) → ℝ, Continuous f →
    (∫ w, f (Z w) ∂μ) = ∫ z, chance R e (effects A) z * f z ∂prior E

/-- A realization of a finite observation, with the same physical
    operation at each record for all choices of the final report.
    The future kernel carries *unnormalized* child laws. -/
inductive Prefix (e : Basis E J K) (R : RingHaar.Ring E)
    (Z : Ω → E → Circle) (visible : View Ω) :
    Lab E K → Measure Ω → Prop
  | stop {A : Lab E K} {μ : Measure Ω} (w : Ω) (obs : OneRecord visible μ w)
      (law : Marginal e R Z μ A) : Prefix e R Z visible A μ
  | act {I : Type} [MeasurableSpace I] {ν : Measure I} [IsFiniteMeasure ν]
      {A : Lab E K} {O : Type} [Fintype O] [DecidableEq O]
      (a : E) (F : Family ν (A a).space O) (future : Kernel I Ω) (S : Set I)
      (full : ∀ᵐ j ∂ν, j ∈ S)
      (each : ∀ j ∈ S, Prefix e R Z visible (advance A a F j) (future j)) :
      Prefix e R Z visible A ((future ∘ₖ Kernel.const Unit ν) ())

variable {e R Z visible} {μ : Measure Ω} {A : Lab E K} {U : Ω → Report E}

omit [Fintype E] [DecidableEq E] in
theorem same {w : Ω} (h : OneRecord visible μ w) (u : reads visible U) (i : E) :
    ∀ᵐ v ∂μ, (U v).value i = (U w).value i :=
  (h _ ((measurableSet_singleton ((U w).value i)).preimage (u i))).mono
    fun _ hv => hv.mpr rfl

theorem constant {w : Ω} (h : OneRecord visible μ w) (u : reads visible U)
    (law : Marginal e R Z μ A) (int : Integrable (sample R Z U) μ) :
    score R Z μ U = pay e R (effects A) (U w) := by
  funext i
  rw [score,eval_integral int.eval]
  have ct : Continuous fun z => cosine R ((U w).value i) i z := by
    unfold cosine edge
    fun_prop
  refine (integral_congr_ae ((same h u i).mono
    (fun v hv => show sample R Z U v i = cosine R ((U w).value i) i (Z v) by
      rw [sample,hv]))).trans ((law _ ct).trans ?_)
  simp only [chance,pay,div_mul_eq_mul_div,integral_div]

theorem Prefix.realize (h : Prefix e R Z visible A μ) (u : reads visible U)
    (int : Integrable (sample R Z U) μ) :
    RingMemory.Tree.{0} e R A (score R Z μ U) := by
  induction h with
  | stop w obs law =>
    rw [constant obs u law int]
    exact Tree.stop _ _
  | @act I _ ν _ A O _ _ a F future S full each ih =>
    have valid : ∀ᵐ j ∂ν, Integrable (sample R Z U) (future j) := int.ae_of_comp
    have integ : Integrable (fun j => score R Z (future j) U) ν := int.integral_comp
    have add : score R Z ((future ∘ₖ Kernel.const Unit ν) ()) U =
        ∫ j, score R Z (future j) U ∂ν := Kernel.integral_comp int
    rw [add]
    exact Tree.act a F integ.1 {j | j ∈ S ∧ Integrable (sample R Z U) (future j)}
      (full.and valid) (fun j hj => ih j hj.1 hj.2)

/-- The Born marginal at every prefix follows from the leaf marginals
    and completeness. Hidden phases are never conditioned on a readout. -/
theorem Prefix.phase_test (h : Prefix e R Z visible A μ)
    {f : (E → Circle) → ℝ} (hf : Continuous f) (int : Integrable (f ∘ Z) μ) :
    (∫ w, f (Z w) ∂μ) = RingMass.tested e R f (effects A) := by
  induction h with
  | stop w obs law => exact law _ hf
  | @act I _ ν _ A O _ _ a F future S full each ih =>
    have valid : ∀ᵐ j ∂ν, Integrable (f ∘ Z) (future j) := int.ae_of_comp
    refine (Kernel.integral_comp int).trans ?_
    refine Eq.trans ?_ (RingMass.conserve_test e R A a F hf).2
    apply integral_congr_ae
    exact (full.and valid).mono fun j hj => ih j hj.1 hj.2

theorem Prefix.prior_law [IsFiniteMeasure μ] [DecidableEq K] [DecidableEq J] [Nonempty J]
    (h : Prefix e R Z visible A μ) (init : effects A = RingRun.identity E K)
    (z : Measurable Z) : μ.map Z = prior E := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have ok := f.integrable (μ.map Z)
  rw [integral_map z.aemeasurable ok.1,
    h.phase_test f.continuous ((integrable_map_measure ok.1 z.aemeasurable).mp ok),
    init,RingMass.tested]
  simp only [RingEncoding.full,one_mul]

end RingRecord
