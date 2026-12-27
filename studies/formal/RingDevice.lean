import Formal.RingImplementation

/-!
Strict finite realizations. The memory at each station is always the
same space as its padded input. The actual accumulated matrices travel
down the tree. Every instrument is complete on the entire local space,
including the unreachable complement, even after a singular prefix.
-/
noncomputable section
namespace RingDevice
open RingObservation RingAffine RingGram RingTrace RingRun RingInstruments
open RingContinuum RingRealize RingBorn RingForest RingProduct Matrix
open scoped ComplexOrder

variable {E K J : Type} [Fintype E] [DecidableEq E] [Fintype J]
    [Fintype K] [DecidableEq K]
    {e : Basis E J K} {R : RingHaar.Ring E} {M : States E K} {x : E → ℝ}

def effects (A : States E K) : States E K := fun i => gram (A i)
def next (A : States E K) (a : E) (B : Mat K) := Function.update A a (B * A a)

inductive Device (e : Basis E J K) (R : RingHaar.Ring E) : States E K → (E → ℝ) → Prop
  | stop (A : States E K) (U : Report E) : Device e R A (pay e R (effects A) U)
  | act {I : Type} [Fintype I] {A : States E K} {y : I → E → ℝ} (a : E) (B : I → Mat K)
      (complete : ∑ i, gram (B i) = 1) (each : ∀ i, Device e R (next A a (B i)) (y i)) :
      Device e R A (∑ i, y i)

omit [Fintype E] [DecidableEq E] [DecidableEq K] in
theorem positive (A : States E K) : Positive (effects A) :=
  fun _ => posSemidef_conjTranspose_mul_self _

theorem Device.procedure {A : States E K} (h : Device e R A x) :
    Procedure e R (effects A) x := by
  induction h with
  | stop A U => exact Procedure.stop _ (positive A) U
  | @act I _ A y a B complete _ ih =>
    apply Procedure.act (O := fun _ => K) (a := a) (A a) B (positive A) rfl _ _ _ ih
    · rw [complete,Matrix.one_mul]
    · intro i; simp [effects,next]
    · intro i j d; simp [effects,next,d]

omit [DecidableEq K] in
theorem empty_score (e : Basis E J K) (R : RingHaar.Ring E) (U : Report E)
    {a : E} {A : States E K} (h : A a = 0) : pay e R (effects A) U = 0 := by
  have z : joint (effects A) = 0 := by
    ext i j
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [effects,h,gram])
  funext i
  simp [pay,intensity,reduce,z,fold]

/-- Any fixed accumulated matrices with the desired effects suffice. -/
theorem realize [Nonempty K] (h : Run e R M x) (A : States E K) (start : effects A = M) :
    Device e R A x := by
  induction h generalizing A with
  | row v U =>
    rw [← row_pay,← start]
    exact Device.stop _ _
  | @split I _ a M N y _ same total each ih =>
    haveI : Nonempty E := ⟨a⟩
    let F (i : I) := N i a
    have pos (i : I) : (F i).PosSemidef := (each i).ready.ok a
    have mass : ∑ i, F i = gram (A a) := total.trans (congrFun start a).symm
    let B : Option I → Mat K
      | some i => post (A a) (F i)
      | none => complement (A a)
    let w : Option I → E → ℝ := fun o => Option.elim o 0 y
    have s : ∑ i, w i = ∑ i, y i := by simp [Fintype.sum_option,w]
    rw [← s]
    apply Device.act a B
    · simpa [Fintype.sum_option,B,add_comm] using (complete (A a) pos mass).1
    intro o
    cases o with
    | none =>
      have d : next A a (B none) a = 0 := by
        rw [next,Function.update_self]
        exact (complete (A a) pos mass).2
      let U : Report E := ⟨fun _ => 1,fun _ => norm_one⟩
      change Device e R _ 0
      rw [← empty_score e R U d]
      exact Device.stop _ _
    | some i =>
      apply ih i
      funext j
      by_cases eq : j = a
      · subst j
        rw [effects,next,Function.update_self]
        exact congrArg gram (step (A a) pos mass i) |>.trans (root_gram (pos i))
      rw [same i j eq,← start,effects,next,Function.update_of_ne eq]
      rfl

theorem at_root [Nonempty K] : Device e R (identity E K) x ↔ Procedure e R (identity E K) x := by
  have eq : effects (identity E K) = identity E K := by
    funext j; simp [effects,identity,gram]
  exact ⟨fun h => eq ▸ h.procedure,fun h => realize h.run _ eq⟩

end RingDevice
