import Formal.RingDensity

/-!
A local instrument specified by a positive Choi measure and the
trace-preservation equation. We use the convention
C[(o,d),(p,e)] = sum_i conj(K_i[o,d]) K_i[p,e]. Retaining the
Kraus index in an output register gives one rectangular density.
Tracing out that register recovers every entry on every event.
-/
noncomputable section
namespace RingChoi
open RingGram RingRadon RingDensity RingImplementation Matrix MeasureTheory
open RingObservation RingTrace RingAffine RingContinuum
open scoped ComplexConjugate

universe u
variable {Ω : Type u} [MeasurableSpace Ω]
    {O D : Type} [Fintype O] [Fintype D]

def marginal (O D : Type) [Fintype O] [Fintype D] :
    Entries (O × D) →L[ℝ] Entries D :=
  LinearMap.toContinuousLinearMap {
    toFun := fun G j k => ∑ o, G (o,j) (o,k)
    map_add' := by
      intro P Q
      funext j k
      simp [Finset.sum_add_distrib]
    map_smul' := by
      intro r P
      funext j k
      simp [Finset.smul_sum] }

variable [DecidableEq O] [DecidableEq D] (Q : PositiveMeasure Ω (O × D))

def TP : Prop := marginal O D (entries (Q.value Set.univ)) = entries 1

def stack (x : Ω) : Matrix ((O × D) × O) D ℂ :=
  Matrix.of fun a k => root Q x a.1 (a.2,k)

theorem measurable_stack (a : (O × D) × O) (k : D) :
    Measurable fun x => stack Q x a k :=
  (measurable_pi_iff.mp (measurable_pi_iff.mp (measurable_root Q) a.1) (a.2,k))

theorem entry (x : Ω) (o p : O) (j k : D) :
    (∑ i, conj (stack Q x (i,o) j) * stack Q x (i,p) k) =
      safe Q x (o,j) (p,k) := by
  have h := congrArg (fun M : Mat (O × D) => M (o,j) (p,k)) (factor Q x)
  simpa only [stack,gram,Matrix.mul_apply,conjTranspose_apply,starRingEnd_apply,
    Matrix.of_apply] using h

theorem event {s : Set Ω} (hs : MeasurableSet s) (o p : O) (j k : D) :
    (∫ x in s, ∑ i, conj (stack Q x (i,o) j) * stack Q x (i,p) k ∂Q.law) =
      Q.coord (o,j) (p,k) s := by
  simp only [entry]
  have h : Integrable (safe Q) (Q.law.restrict s) := (RingDensity.integrable Q).integrableOn
  rw [← eval_integral (h.eval (o,j)).eval,← eval_integral h.eval,recover Q hs]
  rfl

theorem trace_output (x : Ω) : entries (gram (stack Q x)) = marginal O D (safe Q x) := by
  funext j k
  change (gram (stack Q x)) j k = ∑ o, safe Q x (o,j) (o,k)
  rw [gram,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [conjTranspose_apply,← starRingEnd_apply,entry]

theorem integrable : Integrable (fun x => entries (gram (stack Q x))) Q.law := by
  simp_rw [trace_output]
  exact (marginal O D).integrable_comp (RingDensity.integrable Q)

theorem complete (h : TP Q) :
    (∫ x, entries (gram (stack Q x)) ∂Q.law) = entries 1 := by
  simp_rw [trace_output]
  rw [(marginal O D).integral_comp_comm (RingDensity.integrable Q),RingDensity.total]
  exact h

/-- Pull the instrument back through the current local memory and
    attach any measurable, integrable continuation on a full set. -/
theorem step {E K J : Type} [Fintype E] [DecidableEq E] [Fintype K] [Fintype J]
    {e : Basis E J K} {R : RingHaar.Ring E} {M : States E K} {a : E}
    {N : Ω → States E K} {y : Ω → E → ℝ}
    (h : TP Q) (A : Matrix D K ℂ) (ok : Positive M)
    (start : M a = gram A)
    (active : ∀ᵐ x ∂Q.law, N x a = gram (stack Q x * A))
    (passive : ∀ᵐ x ∂Q.law, Change a M (N x))
    (score : Integrable y Q.law)
    (child : ∀ᵐ x ∂Q.law, Readout.{u} e R (N x) (y x)) :
    Readout.{u} e R M (∫ x, y x ∂Q.law) :=
  instrument (O := fun _ => (O × D) × O) A (stack Q) ok start active passive
    (integrable Q) (complete Q h) score rfl child

end RingChoi
