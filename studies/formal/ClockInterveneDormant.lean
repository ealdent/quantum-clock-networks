import Formal.ClockInterveneExposure

/-! Attach any number of monitored memory levels, with an arbitrary
spectrum. It suffices to take a single occupied energy eigenvector to
show the hidden-correlation cost is sharp for each such apparatus. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

namespace Pulse
open scoped Classical
variable {M : Type}

abbrev Register (M : Type) := (Pair × M) × Pair
def place (m : M) (x : Box) : Register M := ((x.1,m),x.2)
def erase (x : Register M) : Box := (x.1.1,x.2)

def store (m : M) (ρ : Table Box) : Table (Register M) :=
  fun x y => if x.1.2 = m then if y.1.2 = m then ρ (erase x) (erase y) else 0 else 0

theorem stored_state [Fintype M] (m : M) {ρ : Table Box} (s : State ρ) :
    State (store m ρ) := by
  constructor
  · have q := s.one
    simp only [total,store,erase,Fintype.sum_prod_type (α₁ := Pair),
      Fintype.sum_prod_type (α₂ := Pair)] at q ⊢
    simpa [sum_ite_irrel] using q
  obtain ⟨J,f,v,k⟩ := s.gram
  refine ⟨J,f,fun x j => if x.1.2 = m then v (erase x) j else 0,?_⟩
  intro x y
  by_cases a : x.1.2 = m <;> by_cases b : y.1.2 = m <;> simp [store,a,b,k]

def outside (K : M → ℝ) := sumLaw (sumLaw energy K) energy
theorem total_energy (K : M → ℝ) (x : Register M) :
    outside K x = whole (erase x) + K x.1.2 := by
  simp only [outside,whole,sumLaw,erase]
  ring

theorem store_cut (K : M → ℝ) (m : M) (ρ : Table Box) :
    cut (outside K) (store m ρ) = store m (cut whole ρ) := by
  funext x y
  by_cases a : x.1.2 = m <;> by_cases b : y.1.2 = m <;>
    simp [cut,total_energy,store,a,b]

theorem store_fixed (K : M → ℝ) (m : M) {ρ : Table Box} (s : Invariant whole ρ) :
    Invariant (outside K) (store m ρ) := by
  have k := fixed (outside K) (store m ρ)
  rwa [store_cut,cut_eq s] at k

theorem store_separate [Fintype M] (m : M) (ρ : Table Box) :
    separate (store m ρ) = store m (separate ρ) := by
  have r : right (store m ρ) = right ρ := by
    funext i j
    simp only [right,store,erase,Fintype.sum_prod_type (α₂ := M)]
    simp
  funext i j
  rw [separate,r]
  by_cases a : i.1.2 = m <;> by_cases b : j.1.2 = m <;>
    simp [store,separate,left,tensor,withProgram,erase,a,b]

variable [Fintype M]

theorem sum_store (m : M) (f : Register M → ℂ) :
    (∑ i, if i.1.2 = m then f i else 0) = ∑ x : Box, f (place m x) := by
  simp only [place,Fintype.sum_prod_type (α₂ := Pair),Fintype.sum_prod_type (α₂ := M)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp

theorem weigh_store (m : M) (ρ : Table Box) (F : Table (Register M)) :
    weight (store m ρ) F = weight ρ (fun i j => F (place m i) (place m j)) := by
  simp only [weight,store,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero]
  rw [sum_store]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_store]
  rfl

omit [Fintype M] in
theorem restrict_binary (m : M) {F : Table (Register M)} (h : Binary F) :
    Binary (fun i j => F (place m i) (place m j)) := by
  refine ⟨lift_pos h.yes _,?_⟩
  have e : (diagOne - (fun i j => F (place m i) (place m j))) =
      (fun i j => (diagOne - F : Table (Register M)) (place m i) (place m j)) := by
    funext i j
    simp [diagOne,place,Prod.ext_iff]
  rw [e]
  exact lift_pos h.no _

theorem store_close (m : M) {ρ : Table Box} {d : ℝ} (l : Link ρ d) :
    Close (store m ρ) (separate (store m ρ)) d := by
  intro F b
  rw [store_separate,weigh_store,weigh_store]
  exact l _ (restrict_binary m b)
end Pulse

end ClockNetwork.Intervene.Carrier
