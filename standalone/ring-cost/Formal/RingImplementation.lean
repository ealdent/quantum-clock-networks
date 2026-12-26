import Formal.RingContinuum
import Formal.RingRealize

/-!
The physical interface. A local Kraus density with a complete integral
induces the required conditional effect law. Conversely any finite
split of pulled-back positive effects can be implemented locally. The
integral and finite descriptions have the very same score vectors.
-/
noncomputable section
namespace RingImplementation
open RingObservation RingAffine RingGram RingTrace RingRun RingInstruments
open RingContinuum RingRealize RingBorn MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

universe u
variable {E K J D : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype J]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D]
    {e : Basis E J K} {R : RingHaar.Ring E} {M : States E K} {x : E → ℝ}

theorem implement (h : Run e R M x) : Procedure e R M x := by
  induction h with
  | row v U =>
    rw [← row_pay]
    exact Procedure.stop _ (pure_pos _) _
  | @split I _ a M N y ok same total each ih =>
    let A := CFC.sqrt (M a)
    let F (i : I) := N i a
    have start : gram A = M a := root_gram (ok a)
    have positive (i : I) : (F i).PosSemidef := (each i).ready.ok a
    have mass : ∑ i, F i = gram A := total.trans start.symm
    apply Procedure.act (O := fun _ => K) A (fun i => post A (F i)) ok start.symm _ _ same ih
    · rw [sum_post A positive mass,supported]
    · intro i
      rw [step A positive mass,root_gram (positive i)]

theorem finite_iff : Procedure e R M x ↔ Run e R M x := ⟨Procedure.run,implement⟩

theorem compression (h : Readout.{u} e R M x) : Procedure e R M x := implement h.finite

theorem continuum_iff : Readout.{0} e R M x ↔ Procedure e R M x :=
  ⟨compression,fun h => of_run h.run⟩

abbrev Entries (D : Type) := D → D → ℂ
def entries (A : Mat D) : Entries D := fun j k => A j k

def pull (A : Matrix D K ℂ) : Entries D →L[ℝ] Entries K :=
  LinearMap.toContinuousLinearMap {
    toFun := fun P => entries (Aᴴ * Matrix.of P * A)
    map_add' := by
      intro P Q
      change entries (Aᴴ * (Matrix.of P + Matrix.of Q) * A) = _
      rw [Matrix.mul_add,Matrix.add_mul]
      rfl
    map_smul' := by
      intro r P
      change entries (Aᴴ * (r • Matrix.of P) * A) = _
      rw [Matrix.mul_smul,Matrix.smul_mul]
      rfl }

omit [Fintype K] [Nonempty K] [DecidableEq K] in
theorem pull_gram {O : Type} [Fintype O] (A : Matrix D K ℂ) (B : Matrix O D ℂ) :
    pull A (entries (gram B)) = entries (gram (B * A)) := by
  change entries (Aᴴ * (Bᴴ * B) * A) = _
  rw [gram,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : E} {N : Ω → States E K} {y : Ω → E → ℝ}

omit [DecidableEq E] [Nonempty E] [Nonempty K] [DecidableEq K] in
theorem density [DecidableEq D] {O : Ω → Type} [∀ i, Fintype (O i)]
    (A : Matrix D K ℂ) (B : ∀ i, Matrix (O i) D ℂ)
    (start : M a = gram A) (local_op : ∀ᵐ i ∂μ, N i a = gram (B i * A))
    (integrable : Integrable (fun i => entries (gram (B i))) μ)
    (complete : (∫ i, entries (gram (B i)) ∂μ) = entries 1)
    (score : Integrable y μ) (total : (∫ i, y i ∂μ) = x) :
    Law μ a M x N y := by
  have ae : (fun i => pull A (entries (gram (B i)))) =ᵐ[μ] (fun i => entries (N i a)) :=
    local_op.mono fun i d => (pull_gram A (B i)).trans (congrArg entries d.symm)
  have eq : (∫ i, entries (N i a) ∂μ) = entries (M a) := by
    rw [← integral_congr_ae ae,(pull A).integral_comp_comm integrable,complete,start]
    change entries (Aᴴ * (1 : Mat D) * A) = _
    rw [Matrix.mul_one]
    rfl
  have int : Integrable (fun i => pair (N i a) (y i)) μ :=
    (((pull A).integrable_comp integrable).congr ae).prodMk score
  refine ⟨int,Prod.ext ?_ ?_⟩
  · exact ((ContinuousLinearMap.fst ℝ (Entries K) (E → ℝ)).integral_comp_comm int).symm.trans eq
  · exact ((ContinuousLinearMap.snd ℝ (Entries K) (E → ℝ)).integral_comp_comm int).symm.trans total

omit [Nonempty E] [Nonempty K] [DecidableEq K] in
theorem instrument [DecidableEq D] {O : Ω → Type} [∀ i, Fintype (O i)]
    (A : Matrix D K ℂ) (B : ∀ i, Matrix (O i) D ℂ) (ok : Positive M)
    (start : M a = gram A) (local_op : ∀ᵐ i ∂μ, N i a = gram (B i * A))
    (passive : ∀ᵐ i ∂μ, Change a M (N i))
    (integrable : Integrable (fun i => entries (gram (B i))) μ)
    (complete : (∫ i, entries (gram (B i)) ∂μ) = entries 1)
    (score : Integrable y μ) (total : (∫ i, y i ∂μ) = x)
    (child : ∀ᵐ i ∂μ, Readout.{u} e R (N i) (y i)) :
    Readout.{u} e R M x :=
  Readout.step μ ok passive (density A B start local_op integrable complete score total)
    {i | Readout.{u} e R (N i) (y i)} child (fun _ h => h)

end RingImplementation
