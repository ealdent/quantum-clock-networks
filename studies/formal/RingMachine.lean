import Formal.RingMass

/-!
A protocol can revisit classical records or continue at every depth.
A record either reports or specifies the next station, instrument and
successor record. At the cutoff an unfinished branch reports with a
fair random sign. It counts as a trial, contributing zero in expectation.
-/
noncomputable section
namespace RingMachine
open MeasureTheory RingObservation RingGram RingRun RingAffine RingMemory
open RingProduct RingImplementation RingEncoding RingCosine RingForest RingHaar
open RingBorn RingMass RingInstruments RingScale RingContinuum RingGraph RingStation

variable {V E K J : Type} [Fintype E] [DecidableEq E] [Fintype J]
    [Fintype K] {e : Basis E J K} {R : RingHaar.Ring E}

structure Decision (A : V → Lab E K) (v : V) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  [small : IsFiniteMeasure μ]
  a : E
  O : Type
  [dim : Fintype O]
  [de : DecidableEq O]
  op : Family μ (A v a).space O
  next : Ω → V
  carries : ∀ᵐ w ∂μ, A (next w) = advance (A v) a op w

attribute [instance] Decision.ms Decision.small Decision.dim Decision.de

structure Machine (V E K : Type) [Fintype K] [DecidableEq E] where
  lab : V → Lab E K
  atRecord : (v : V) → Report E ⊕ Decision lab v

variable (D : Machine V E K)
def M (v : V) := effects (D.lab v)

def tally {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : V → Report E → B) : ℕ → V → B
  | 0, v => match D.atRecord v with
    | .inl U => f v U
    | .inr _ => 0
  | n+1, v => match D.atRecord v with
    | .inl U => f v U
    | .inr d => ∫ w, tally f n (d.next w) ∂d.μ

def mass (e : Basis E J K) (R : RingHaar.Ring E) := tally D (fun v _ => weight e R (M D v))
def score (e : Basis E J K) (R : RingHaar.Ring E) := tally D (fun v => pay e R (M D v))

def Regular (e : Basis E J K) (R : RingHaar.Ring E) :=
  ∀ v (d : Decision D.lab v), D.atRecord v = .inr d → ∀ n,
    AEStronglyMeasurable (fun w => mass D e R n (d.next w)) d.μ ∧
    AEStronglyMeasurable (fun w => score D e R n (d.next w)) d.μ

theorem halt {v : V} {U} (h : D.atRecord v = .inl U)
    (e : Basis E J K) (R : RingHaar.Ring E) (n : ℕ) :
    mass D e R n v = weight e R (M D v) ∧ score D e R n v = pay e R (M D v) U := by
  cases n <;> simp [mass,score,tally,h]

theorem pending {v : V} {d} (h : D.atRecord v = .inr d)
    (e : Basis E J K) (R : RingHaar.Ring E) :
    mass D e R 0 v = 0 ∧ score D e R 0 v = 0 := by
  simp [mass,score,tally,h]

theorem step {v : V} {d} (h : D.atRecord v = .inr d)
    (e : Basis E J K) (R : RingHaar.Ring E) (n : ℕ) :
    mass D e R (n+1) v = ∫ w, mass D e R n (d.next w) ∂d.μ ∧
    score D e R (n+1) v = ∫ w, score D e R n (d.next w) ∂d.μ := by
  simp [mass,score,tally,h]

theorem law {v : V} (d : Decision D.lab v) (e : Basis E J K) (R : RingHaar.Ring E) :
    Integrable (fun w => weight e R (M D (d.next w))) d.μ ∧
    (∫ w, weight e R (M D (d.next w)) ∂d.μ) = weight e R (M D v) := by
  obtain ⟨int,eq⟩ := conservation e R (D.lab v) d.a d.op
  have h : (fun w => weight e R (M D (d.next w))) =ᵐ[d.μ]
      (fun w => weight e R (effects (advance (D.lab v) d.a d.op w))) :=
    d.carries.mono (fun _ w => congrArg (fun x => weight e R (effects x)) w)
  exact ⟨int.congr h.symm,(integral_congr_ae h).trans eq⟩

variable [Nonempty E] [Nonempty K]

theorem neutral (e : Basis E J K) (R : RingHaar.Ring E) (A : Lab E K) :
    Run e R (effects A) 0 := by
  let a := Classical.arbitrary E
  let U : Report E := ⟨fun _ => 1,fun _ => norm_one⟩
  have first := refine_all e R U (ok A)
  have h := RingScale.add a (ok A) (scale a (by norm_num : (0:ℝ) ≤ 1/2) first)
    (scale a (by norm_num : (0:ℝ) ≤ 1/2) (RingIntegrable.flip first))
  rw [← add_smul,show (1:ℝ)/2 + 1/2 = 1 by norm_num,one_smul,Function.update_eq_self,
    smul_neg,add_neg_cancel] at h
  exact h

theorem finite (reg : Regular D e R) (n : ℕ) (v : V) : Run e R (M D v) (score D e R n v) := by
  induction n generalizing v with
  | zero =>
    cases h : D.atRecord v with
    | inl U =>
      rw [(halt D h e R _).2]
      exact refine_all e R U (ok _)
    | inr d =>
      rw [(pending D h e R).2]
      exact neutral _ _ _
  | succ n ih =>
    cases h : D.atRecord v with
    | inl U =>
      rw [(halt D h e R _).2]
      exact refine_all e R U (ok _)
    | inr d =>
      rw [(step D h e R n).2]
      let y w := score D e R n (d.next w)
      have child : ∀ᵐ w ∂d.μ, Run e R (effects (advance (D.lab v) d.a d.op w)) (y w) := by
        filter_upwards [d.carries] with w follows
        rw [← follows]
        exact ih _
      have same := Filter.Eventually.of_forall (f := ae d.μ) (passive (D.lab v) d.a d.op)
      have int := RingMemory.integrable (D.lab v) d.a d.op
      have both := int.prodMk (RingIntegrable.continuation same int (reg v d h n).2 child)
      apply combine (ok _) same _ child
      refine ⟨both,Prod.ext ?_ ?_⟩
      · exact ((ContinuousLinearMap.fst ℝ _ (E → ℝ)).integral_comp_comm both).symm.trans
          (restore (D.lab v) d.a d.op)
      exact ((ContinuousLinearMap.snd ℝ _ (E → ℝ)).integral_comp_comm both).symm

end RingMachine
