import Formal.ClockInterveneDormant
import Formal.ClockInterveneTranscript

/-! An uncontrolled correlation with the later meters evades the
switch test. The controls, the visible wires and the final local
tests are unchanged. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

namespace Pulse
open scoped Classical
variable {M X Y : Type}

def leaveAlone (F : Table Box) : Table (Register M) :=
  fun i j => F (erase i) (erase j) * diagOne i.1.2 j.1.2

theorem on_links [Fintype M] {F : Table Box} (h : Positive F) :
    Positive (leaveAlone (M := M) F) := by
  have p : Positive (diagOne (X := M)) := by
    refine ⟨M,inferInstance,diagOne,?_⟩
    intro i j
    simp [diagOne]
  exact times_pos (lift_pos h erase) (lift_pos p (fun i : Register M => i.1.2))

theorem extended [Fintype M] {F : Table Box} (h : Binary F) :
    Binary (leaveAlone (M := M) F) := by
  refine ⟨on_links h.yes,?_⟩
  have e : diagOne - leaveAlone (M := M) F = leaveAlone (diagOne - F) := by
    funext i j
    by_cases z : i.1.2 = j.1.2
    · simp [leaveAlone,diagOne,erase,Prod.ext_iff,z]
    simp [leaveAlone,diagOne,erase,Prod.ext_iff,z]
  rw [e]
  exact on_links h.no

theorem conserving (K : M → ℝ) {F : Table Box} (h : Invariant whole F) :
    Invariant (outside K) (leaveAlone F) := by
  intro i j e
  by_cases z : i.1.2 = j.1.2
  · have w : whole (erase i) ≠ whole (erase j) := by
      exact fun k => e (by rw [total_energy,total_energy,z,k])
    simp [leaveAlone,h _ _ w]
  simp [leaveAlone,diagOne,z]

theorem store_pulse (E : X → ℝ) (G : Y → ℝ) (m : X × Y) (ρ : Table Box) (a b : Bool) :
    operate (localGate E G a b) (store m ρ) = store m (set a b ρ) := by
  have z (x : Pair × X × Y) : localGate E G a b x = phase a b x.1 * links E G a b x := by
    simp only [localGate,split_arm,phase,links]
    ring
  funext i j
  by_cases r : i.1.2 = m
  · by_cases s : j.1.2 = m
    · simp only [operate,kick,z,store,r,s,if_true,PairTest.set,erase,map_mul]
      have u : links E G a b j.1 = links E G a b i.1 := by simp only [links,r,s]
      rw [u]
      calc
        _ = (links E G a b i.1 * conj (links E G a b i.1)) *
            (phase a b i.1.1 * conj (phase a b j.1.1) * ρ (i.1.1,i.2) (j.1.1,j.2)) := by ring
        _ = _ := by rw [links_unit,one_mul]
    simp [operate,kick,store,s,r]
  simp [operate,kick,store,r]

variable [Fintype X] [Fintype Y]

theorem store_answer (E : X → ℝ) (G : Y → ℝ) (m : X × Y) (ρ F : Table Box) (a b : Bool) :
    weight (operate (localGate E G a b) (store m ρ)) (leaveAlone F) =
    weight (set a b ρ) F := by
  rw [store_pulse,weigh_store]
  simp only [leaveAlone,erase,place,diagOne,if_true,mul_one]

theorem same_signs (E : X → ℝ) (G : Y → ℝ) (m : X × Y) (a b r s : Bool) :
    weight (operate (localGate E G a b) (store m shadow)) (leaveAlone (detector r s)) =
    count target a b r s := by
  rw [store_answer]
  exact shadow_model.2.2.1 a b r s

/-- Keeping the idle link state, *every* pinching-compatible adaptive
protocol has a stationary explanation, even as the private settings vary. -/
theorem closed (K : M → ℝ) [Fintype M] (m : M) :
    State (store m shadow) ∧ Invariant (outside K) (store m shadow) ∧
    ∀ (A : Type) (f : Policy (Register M) A),
      (∀ pre o, Respects (outside K) (f pre o)) →
      ∀ (path : List A) (F : Table (Register M)), Invariant (outside K) F →
        weight (route f [] (store m shadow) path) F =
          weight (route f [] (store m target) path) F := by
  refine ⟨stored_state m shadow_model.1,store_fixed _ _ shadow_model.2.1,?_⟩
  intro A f h path F k
  have t := transcript f h (store m target) path F k
  rwa [store_cut] at t
end Pulse

end ClockNetwork.Intervene.Carrier
