import Formal.RingPhysical

/-!
A second, state-vector definition of the finite experiment. At an
outcome, multiply the current wavefunction on the one index belonging
to the acting station. Keep the branch unnormalized. Neither effect
factorization nor a law of conditional expectations is assumed here.
-/
noncomputable section
namespace RingLaboratory
open RingPhysical RingObservation RingGram RingRun RingDevice RingEncoding
open RingStation RingGraph RingProduct RingBorn RingForest RingCosine RingHaar
open MeasureTheory Matrix

variable {E K L : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] (R : RingHaar.Ring E) (X : Links E L)

abbrev Ensemble (E K : Type) := (E → Circle) → (E → K) → ℂ

def localAction (a : E) (B : Mat K) (ψ : Ensemble E K) : Ensemble E K :=
  fun z y => ∑ k, B (y a) k * ψ z (Function.update y a k)

def scored (ψ : Ensemble E K) (U : Report E) (i : E) :=
  ∫ z, (∑ y, ‖ψ z y‖^2) * cosine R (U.value i) i z ∂prior E

/-- Finite complete measurements with an arbitrary adaptive choice of
    site and one arbitrary vector of unit reports on each record. -/
inductive Experiment (R : RingHaar.Ring E) : Ensemble E K → (E → ℝ) → Prop
  | report (ψ : Ensemble E K) (U : Report E) : Experiment R ψ (scored R ψ U)
  | measure {I : Type} [Fintype I] {ψ : Ensemble E K} {y : I → E → ℝ}
      (a : E) (B : I → Mat K) (complete : ∑ i, gram (B i) = 1)
      (each : ∀ i, Experiment R (localAction a (B i) ψ) (y i)) :
      Experiment R ψ (∑ i, y i)

def after (A : E → Mat (Input L)) : Ensemble E (Input L) :=
  fun z => joint A *ᵥ state R X z

theorem initial : after R X (identity E _) = state R X := by
  funext z
  rw [after,joint_identity,one_mulVec]

omit [DecidableEq K] in
theorem multiply (A : E → Mat K) (a : E) (B : Mat K) (x y : E → K) :
    joint (RingDevice.next A a B) y x =
    ∑ k, B (y a) k * joint A (Function.update y a k) x := by
  let r := ∏ i ∈ Finset.univ.erase a, A i (y i) (x i)
  have hi (k : K) : joint A (Function.update y a k) x = A a k (x a) * r := by
    rw [joint,of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ a),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i h => by rw [Function.update_of_ne (Finset.mem_erase.mp h).1]
  rw [joint,of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have eq : (∏ i ∈ Finset.univ.erase a, RingDevice.next A a B i (y i) (x i)) = r := by
    exact Finset.prod_congr rfl fun i h => by
      rw [RingDevice.next,Function.update_of_ne (Finset.mem_erase.mp h).1]
  rw [eq,RingDevice.next,Function.update_self,mul_apply,Finset.sum_mul]
  simp only [hi,mul_assoc]

theorem evolve (A : E → Mat (Input L)) (a : E) (B : Mat (Input L)) :
    localAction a B (after R X A) = after R X (RingDevice.next A a B) := by
  funext z y
  simp only [localAction,after,mulVec,dotProduct,Finset.mul_sum,multiply,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem agrees (A : E → Mat (Input L)) (U : Report E) :
    scored R (after R X A) U = pay (basis R X) R (effects A) U :=
  funext fun i => (RingPhysical.terminal R X A U i).symm

theorem from_state {ψ : Ensemble E (Input L)} {x : E → ℝ} (h : Experiment R ψ x)
    (A : E → Mat (Input L)) (eq : ψ = after R X A) :
    Device (basis R X) R A x := by
  induction h generalizing A with
  | report ψ U =>
    rw [eq,agrees]
    exact Device.stop _ _
  | measure a B complete _ ih =>
    apply Device.act a B complete
    exact fun i => ih i _ (by rw [eq,evolve])

theorem to_state {A : E → Mat (Input L)} {x : E → ℝ}
    (h : Device (basis R X) R A x) : Experiment R (after R X A) x := by
  induction h with
  | stop A U =>
    rw [← agrees]
    exact Experiment.report _ _
  | act a B complete _ ih =>
    apply Experiment.measure a B complete
    intro i
    rw [evolve]
    exact ih i

theorem reduction {x : E → ℝ} :
    Experiment R (state R X) x ↔ Device (basis R X) R (identity E _) x := by
  refine ⟨fun h => from_state R X h _ (initial R X).symm,fun h => ?_⟩
  simpa only [initial] using to_state R X h

end RingLaboratory
