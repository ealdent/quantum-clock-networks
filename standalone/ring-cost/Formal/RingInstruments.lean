import Formal.RingBorn

/-!
End-to-end finite instruments. Local Kraus maps act on accumulated
rectangular operators. The next acting site, local output dimensions,
reports and subtrees can depend on the full record. A stopping branch
may keep a quantum memory at every site. Refining those memories leaves
all scalar scores unchanged and requires no new Bell pairs.
-/
noncomputable section
namespace RingInstruments
open RingObservation RingAffine RingGram RingForest RingFourier RingKraus
open RingTrace RingRun RingBorn RingStation RingGraph Matrix
open scoped ComplexOrder MatrixOrder

variable {I E J K : Type} [Fintype E] [DecidableEq E] [Fintype J] [Fintype K]
    {M : States E K} (e : Basis E J K) (R : RingHaar.Ring E)

theorem refine_subset (U : Report E) (s : Finset E) (ok : Positive M)
    (rest : ∀ j ∉ s, ∃ f, M j = pureBlock f) : Run e R M (pay e R M U) := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    choose v hv using fun j => rest j (Finset.notMem_empty j)
    have d : M = RingObservation.rank v := funext hv
    rw [d,row_pay]
    exact Run.row _ _
  | @insert a s ha ih =>
    obtain ⟨A,d⟩ := RingGram.factor (ok a)
    let f (i : K) := fun k => A i k
    let N (i : K) := Function.update M a (pureBlock (f i))
    have same (i : K) : Change a M (N i) :=
      fun j hj => Function.update_of_ne hj _ _
    have sum : ∑ i, N i a = M a := by
      simp only [N,Function.update_self,d]
      exact refine_rows A
    rw [← pay_sum e R same sum U]
    apply Run.split ok same sum
    intro i
    apply ih
    · intro j
      by_cases hj : j = a
      · rw [hj,show N i a = _ from Function.update_self _ _ _,pure_gram]
        exact posSemidef_conjTranspose_mul_self _
      · rw [same i j hj]
        exact ok _
    · intro j hj
      by_cases v : j = a
      · exact ⟨f i,by simp [v,N]⟩
      · rw [same i j v]
        exact rest _ (by simp [v,hj])

theorem refine_all (U : Report E) (ok : Positive M) : Run e R M (pay e R M U) :=
  refine_subset e R U Finset.univ ok (fun j hj => False.elim (hj (Finset.mem_univ j)))

/-- Postcomposition at one site. This formulation includes restrictions
    to the reached subspace. Hidden Kraus labels can remain in the tree
    with a repeated continuation and repeated report. -/
inductive Procedure (e : Basis E J K) (R : RingHaar.Ring E) : States E K → (E → ℝ) → Prop
  | stop (M : States E K) (ok : Positive M) (U : Report E) :
      Procedure e R M (pay e R M U)
  | act {I : Type} [Fintype I] {a : E} {M : States E K} {N : I → States E K}
      {x : I → E → ℝ} {D : Type} [Fintype D] {O : I → Type} [∀ i, Fintype (O i)]
      (A : Matrix D K ℂ) (B : ∀ i, Matrix (O i) D ℂ)
      (ok : Positive M) (before : M a = gram A)
      (complete : (∑ i, gram (B i)) * A = A)
      (active : ∀ i, N i a = gram (B i * A)) (passive : ∀ i, Change a M (N i))
      (each : ∀ i, Procedure e R (N i) (x i)) : Procedure e R M (∑ i, x i)

variable {e R} {x : E → ℝ}

theorem Procedure.run (p : Procedure e R M x) : Run e R M x := by
  induction p with
  | stop _ ok U => exact refine_all e R U ok
  | act A B ok before complete active passive _ ih =>
    exact Run.split ok passive ((Finset.sum_congr rfl (fun i _ => active i)).trans
      ((split_gram B A complete).trans before.symm)) ih

theorem low_cost_gap [Nonempty E] (R : RingHaar.Ring E) (many : 4 ≤ Fintype.card E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n < RingCost.threshold (Fintype.card E),
      ∀ X : Links E (Fin n), ∀ y,
        Procedure (basis R X) R (identity E _) y →
        mean y ≤ RingScore.optimum (Fintype.card E) - δ := by
  obtain ⟨δ,pos,le⟩ := RingCost.uniform.{0} R many
  exact ⟨δ,pos,fun n low _ _ p => le n low (RingCost.member R le_rfl p.run.fixed)⟩

end RingInstruments
