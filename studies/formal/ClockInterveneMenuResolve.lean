import Formal.ClockInterveneMenuHardware
import Formal.ClockInterveneFreshRegister

/-! One internally randomized experiment is equivalent to the full adaptive fit problem for any restriction on the two-site input. The opponent may prepare both neutral registers too. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
open Decision Decision.Internal
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable (H : A → ℝ) (K : B → ℝ)

omit [Nonempty A] [Nonempty B] in
theorem any_input {S : Table (Full H K)} {L : A × B → ℝ}
    (y : Invariant (fun x => L x.2) S) : Invariant L (right S) :=
  fun i j e => sum_eq_zero fun v _ => y (v,i) (v,j) e

theorem hit_rate (S : Table (Full H K)) (p : Button H) (q : Button K) :
    experiment H K S ((p,q),false,false) + experiment H K S ((p,q),true,true) =
      mass H K * rate (right S) p q := by
  rw [law,law,rate,agree,Pulse.aligned,Pulse.split_weight,add_re,mul_add]
  rfl

omit [Nonempty A] [Nonempty B] in
theorem bit {p : Panel H K} (o : Pair) : accessible H K ((paired H K p).E o) := by
  constructor
  · intro x y e
    exact mul_eq_zero_of_left (lawful (available p.1) o.1 _ _ e) _
  intro x y e
  exact mul_eq_zero_of_right _ (lawful (available p.2) o.2 _ _ e)

theorem indistinguishable {R S : Table (Full H K)} (r : State R) (s : State S) :
    experiment H K R = experiment H K S ↔ allRecords H K (right R) (right S) := by
  constructor
  · intro h
    apply (finite (right_state r) (right_state s)).mpr
    intro p q
    apply mul_left_cancel₀ (lower H K).ne'
    rw [← hit_rate,← hit_rate,h]
  intro h
  have e := reconstruct (right_state r) (right_state s) (necessary h)
  funext ⟨p,o⟩
  rw [law,law]
  have u : weight (right R) ((paired H K p).E o) = weight (right S) ((paired H K p).E o) := by
    rw [← visible_weight (bit H K o),e,visible_weight (bit H K o)]
  rw [Detector.output,Detector.output,u]

def possible (C : Table (A × B) → Prop) (R : Table (Full H K)) :=
  ∃ S : Table (Full H K), State S ∧ C (right S) ∧
    Invariant (fun x => sumLaw H K x.2) S ∧ experiment H K R = experiment H K S

theorem complete (C : Table (A × B) → Prop) {R : Table (Full H K)} (r : State R) :
    possible H K C R ↔ fits C H K (right R) := by
  constructor
  · rintro ⟨S,s,c,v,h⟩
    exact ⟨right S,right_state s,c,any_input H K v,(indistinguishable H K r s).mp h⟩
  rintro ⟨S,s,c,v,h⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty (Panel H K))
  have w : right (Renew.attach p S) = S := by
    funext x y
    simp [right,Renew.attach,Renew.atPosition,tensor,withProgram,outer,diagOne,
      apply_ite (starRingEnd ℂ),ite_mul]
  refine ⟨Renew.attach p S,Renew.attached p s,w.symm ▸ c,?_,
    (indistinguishable H K r (Renew.attached p s)).mpr ?_⟩
  · intro i j e
    simp only [Renew.attach,tensor,withProgram,v i.2 j.2 e,mul_zero]
  rwa [w]
end Menu

end ClockNetwork.Intervene.Visibility
