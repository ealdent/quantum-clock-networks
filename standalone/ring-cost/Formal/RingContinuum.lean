import Formal.RingCone
import Formal.RingScale
import Formal.RingInstruments

/-!
Unnormalized instrument densities with arbitrary outcome measures.
Each acting-site density is taken jointly with the entire score vector
of the continuation. Finite-dimensional integration preserves the cone
of finite effect-tree realizations of that pair, exactly. No atom of
positive probability, compact set of protocols, or uniform depth bound
on a sequence of trees is required.
-/
noncomputable section
namespace RingContinuum
open RingRun RingAffine RingObservation RingGram RingForest RingScale
open RingTrace RingBorn RingInstruments MeasureTheory

universe u
abbrev Data (E K : Type) := (K → K → ℂ) × (E → ℝ)

variable {E K J : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype J] [Fintype K] [Nonempty K] {e : Basis E J K} {R : RingHaar.Ring E}
    {x : E → ℝ} {M : States E K}

def pair (P : Mat K) (x : E → ℝ) : Data E K := (fun i j => P i j,x)

def possible (e : Basis E J K) (R : RingHaar.Ring E) (M : States E K) (a : E) : Set (Data E K) :=
  {z | Run e R (Function.update M a (Matrix.of z.1)) z.2}

theorem stable (e : Basis E J K) (R : RingHaar.Ring E) (ok : Positive M) (a : E) :
    RingCone.Stable (possible e R M a) := by
  refine ⟨RingScale.zero a ok,?_,?_⟩
  · intro x h y g
    exact RingScale.add a ok h g
  · intro t ht z run
    have d := RingScale.scale a ht (show Run e R (Function.update M a (Matrix.of z.1)) z.2 from run)
    rw [times,Function.update_self,Function.update_idem] at d
    exact d

/-- The Bochner integral is entrywise on this finite-dimensional real
    data space. Using the raw, unnormalized continuation means there
    is no extra probability factor outside the integral. -/
def Law {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (a : E)
    (M : States E K) (x : E → ℝ) (N : Ω → States E K) (y : Ω → E → ℝ) :=
  Integrable (fun i => pair (N i a) (y i)) μ ∧
    (∫ i, pair (N i a) (y i) ∂μ) = pair (M a) x

theorem combine {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {a : E}
    {N : Ω → States E K} {y : Ω → E → ℝ} (ok : Positive M)
    (locality : ∀ᵐ i ∂μ, Change a M (N i)) (law : Law μ a M x N y)
    (child : ∀ᵐ i ∂μ, Run e R (N i) (y i)) : Run e R M x := by
  have vals : ∀ᵐ i ∂μ, pair (N i a) (y i) ∈ possible e R M a := by
    filter_upwards [locality,child] with i d r
    change Run e R (Function.update M a (N i a)) (y i)
    rwa [Function.update_eq_iff.mpr ⟨rfl,fun j hj => (d j hj).symm⟩]
  have z := RingCone.integral (stable e R ok a) law.1 vals
  rw [law.2] at z
  change Run e R (Function.update M a (M a)) x at z
  rwa [Function.update_eq_self] at z

/-- Every path is well founded. A full-measure set is enough for a
    continuation. Ω, μ and the instrument may depend on the record. -/
inductive Readout (e : Basis E J K) (R : RingHaar.Ring E) : States E K → (E → ℝ) → Prop
  | stop (M : States E K) (ok : Positive M) (U : Report E) :
      Readout e R M (pay e R M U)
  | step {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) {a : E}
      {M : States E K} {N : Ω → States E K} {x : E → ℝ} {y : Ω → E → ℝ}
      (ok : Positive M) (locality : ∀ᵐ i ∂μ, Change a M (N i)) (law : Law μ a M x N y)
      (A : Set Ω) (full : ∀ᵐ i ∂μ, i ∈ A) (each : ∀ i ∈ A, Readout e R (N i) (y i)) :
      Readout e R M x

theorem Readout.finite (h : Readout.{u} e R M x) : Run e R M x := by
  induction h with
  | stop _ ok U => exact refine_all e R U ok
  | step _ ok loc law _ full _ ih => exact combine ok loc law (full.mono ih)

omit [DecidableEq E] [Nonempty E] [Nonempty K] in
theorem counting {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {a : E} {N : I → States E K} (y : I → E → ℝ) (sum : ∑ i, N i a = M a) :
    Law Measure.count a M (∑ i, y i) N y := by
  refine ⟨integrable_count_iff.mpr (hasSum_fintype _).summable,?_⟩
  rw [integral_count]
  apply Prod.ext
  · funext j k
    rw [Prod.fst_sum]
    simp only [pair,Finset.sum_apply,← Matrix.sum_apply,sum]
  · rw [Prod.snd_sum]; rfl

omit [Nonempty E] [Nonempty K] in
theorem of_run (h : Run e R M x) : Readout.{0} e R M x := by
  induction h with
  | row v U =>
    rw [← row_pay]
    exact Readout.stop _ (pure_pos v) U
  | @split I _ a M N y ok same sum _ ih =>
    letI : MeasurableSpace I := ⊤
    haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    exact Readout.step Measure.count ok (Filter.Eventually.of_forall same) (counting y sum)
      Set.univ (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) (fun i _ => ih i)

theorem equivalent : Readout.{0} e R M x ↔ Run e R M x := ⟨Readout.finite,of_run⟩

end RingContinuum
