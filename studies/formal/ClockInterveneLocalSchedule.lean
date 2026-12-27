import Formal.ClockInterveneParallelInput

/-! Implement the entire answer sheet by fixed local binary comparisons with an energy-conserving joint effect for each possible sheet. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable (J : Laws A B C D)

def both {H : A → ℝ} {K : B → ℝ} (w : Test H K) : Detector (A × B) Pair where
  E v := reports w.P w.Q v.1 v.2
  pos v := (joint_report w.left w.right).pos _ _
  full := by
    have h := (joint_report w.left w.right).full
    rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool,← h]
    unfold Pulse.aligned
    ac_rfl

theorem both_fixed {H : A → ℝ} {K : B → ℝ} (w : Test H K) :
    conserving (sumLaw H K) (both w) :=
  fun v => tensor_fixed (lawful w.left v.1) (lawful w.right v.2)

def inspect (w : Test J.firstSite J.secondSite) :=
  relabel order.symm (Equiv.refl Pair) (both w)

def west (i : A × B) := J.h i.1
def east (i : A × B) := J.k i.2

theorem inspect_fixed (w : Test J.firstSite J.secondSite) :
    conserving (sumLaw (west J + east J) J.meters) (inspect J w) := by
  apply relabel_fixed _ _ (both_fixed _)
  intro x
  simp [west,east,Laws.firstSite,Laws.secondSite,Laws.meters,order,sumLaw]
  ring

abbrev Places (n : ℕ) := Fin n × Pair
def sheets (n : ℕ) := (Equiv.curry (Fin n) Pair Pair).symm

def scheduled (T : Schedule J) (n : ℕ) :=
  run (fun i : Places n => inspect J (T i.2)) (sheets n)

theorem scheduled_fixed (T : Schedule J) (n : ℕ) :
    conserving (sumLaw (energySum (Places n) (west J) + energySum (Places n) (east J))
      (energySum (Places n) J.meters)) (scheduled J T n) :=
  run_fixed _ _ _ (fun _ => inspect_fixed J _)

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem local_results (w : Test J.firstSite J.secondSite)
    (ρ : Table (A × B)) (τ : Table (C × D)) (t : ℝ) (q : Question m) (v : Pair) :
    (inspect J w).output (bench (west J) (east J) t ρ τ q) v =
      signs (readout J ρ τ t q) w.P w.Q v := by
  rw [inspect,relabel_read]
  rfl

theorem actual {ρ : Table (A × B)} {τ : Table (C × D)} (s : State ρ) (u : State τ)
    (t : ℝ) (T : Schedule J) (n : ℕ) (q : Question m) :
    (scheduled J T n).output
      (bench (energySum (Places n) (west J)) (energySum (Places n) (east J)) t
        (series (Places n) ρ) (series (Places n) τ) q) =
      predicted J ρ τ t T m n q := by
  funext v
  rw [scheduled,probabilities _ _ _ s u,Fintype.prod_prod_type]
  simp only [local_results]
  rfl
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
