import Formal.ClockInterveneMenuPaths

/-! One finite experiment with private questions already characterizes the possibility of a single stationary input for every allowed finite adaptive test on the same registers. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable [Fintype A] [Fintype B]
variable {H : A → ℝ} {K : B → ℝ} {R S : Table (A × B)}

def allRecords (H : A → ℝ) (K : B → ℝ) (R S : Table (A × B)) :=
  ∀ (O : Type) (f : Policy (A × B) O), localPolicy H K f →
    ∀ (path : List O) (E : Table (A × B)), Binary E → accessible H K E →
      (weight (route f [] R path) E).re = (weight (route f [] S path) E).re

def sameRates (H : A → ℝ) (K : B → ℝ) (R S : Table (A × B)) :=
  ∀ (p : Button H) (q : Button K), rate R p q = rate S p q

def hit (p : Button H) (q : Button K) :=
  Pulse.aligned (reports (ask p) (ask q))

theorem conserving (p : Button H) (q : Button K) :
    Binary (hit p q) ∧ accessible H K (hit p q) := by
  refine ⟨Pulse.binary_event (joint_report (available p) (available q)),?_,?_⟩
  · intro x y h
    have z (b : Bool) := lawful (available p) b x.1 y.1 h
    simp only [hit,Pulse.aligned,reports,tensor,withProgram,Pi.add_apply,z,zero_mul,add_zero]
  intro x y h
  have z (b : Bool) := lawful (available q) b x.2 y.2 h
  simp only [hit,Pulse.aligned,reports,tensor,withProgram,Pi.add_apply,z,mul_zero,add_zero]

theorem necessary (h : allRecords H K R S) : sameRates H K R S :=
  fun p q => h Unit (fun _ _ => id) (fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩)
    [] (hit p q) (conserving p q).1 (conserving p q).2

theorem sufficient (h : view H K R = view H K S) : allRecords H K R S :=
  fun _ _ hf path _ _ k => congrArg Complex.re (full_path h hf path k)

theorem reconstruct (r : State R) (s : State S) (h : sameRates H K R S) :
    view H K R = view H K S := by
  have z : within H K R S 0 := fun p q => by rw [h p q,sub_self,abs_zero]
  apply same_block.mpr
  intro x y a b
  have g := entries r s z x y a b
  apply sub_eq_zero.mp
  simpa using g

theorem finite (r : State R) (s : State S) :
    allRecords H K R S ↔ sameRates H K R S :=
  ⟨necessary,fun a => sufficient (reconstruct r s a)⟩

def fits (C : Table (A × B) → Prop) (H : A → ℝ) (K : B → ℝ) (R : Table (A × B)) :=
  ∃ S, State S ∧ C S ∧ Invariant (sumLaw H K) S ∧ allRecords H K R S

theorem criterion (C : Table (A × B) → Prop) (H : A → ℝ) (K : B → ℝ) (r : State R) :
    fits C H K R ↔ ∃ S, State S ∧ C S ∧ Invariant (sumLaw H K) S ∧
      view H K R = view H K S := by
  constructor
  · rintro ⟨S,s,x,h,f⟩
    exact ⟨S,s,x,h,reconstruct r s (necessary f)⟩
  rintro ⟨S,s,x,h,z⟩
  exact ⟨S,s,x,h,sufficient z⟩
end Menu

end ClockNetwork.Intervene.Visibility
