import Formal.ClockIntervenePointer
import Formal.ClockInterveneFringe

/-! Store the commands in two separate zero-energy wires, leave them
intact, and write the answers to two further degenerate memory bits.
The two local contacts have no communication channel. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

abbrev Room := Bool × Lab

def controlled (x y : Room) : ℂ :=
  if x.1 = y.1 then contact x.1 x.2 y.2 else 0

theorem controlled_preserves (x y : Room) (h : controlled x y ≠ 0) :
    x.1 = y.1 ∧ energy x.2.1 = energy y.2.1 := by
  rw [controlled] at h
  split at h
  · exact ⟨by assumption,preserves _ _ _ h⟩
  exact False.elim (h rfl)

theorem controlled_unit (x y : Room) :
    ∑ j, controlled x j * conj (controlled y j) = diagOne x y := by
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,k⟩
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  cases a <;> cases b <;> simp [controlled,contact_unit,diagOne]

theorem controlled_onto (x y : Room) :
    ∑ j, controlled j x * conj (controlled j y) = diagOne x y := by
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,k⟩
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  cases a <;> cases b <;> simp [controlled,contact_onto,diagOne]

abbrev Output := Lab × Lab

def finalEnergy (u : Output) := energy u.1.1 + energy u.2.1

/-- The two blank answer bits start at false. Both commands stay put. -/
def amplitude (a b : Bool) (x : Box) (u : Output) : ℂ :=
  contact a (alice x,false) u.1 * contact b (bob x,false) u.2

theorem site_wires (a b : Bool) (x : Box) (u : Output) :
    amplitude a b x u =
      controlled (a,alice x,false) (a,u.1) * controlled (b,bob x,false) (b,u.2) := by
  simp [amplitude,controlled]

theorem two_contacts (a b : Bool) (x y : Box) :
    ∑ u, amplitude a b x u * conj (amplitude a b y u) = diagOne x y := by
  rw [Fintype.sum_prod_type,← both_diag]
  have g (p q : Pair) : diagOne p q = diagOne (p,false) (q,false) := by simp [diagOne]
  rw [g,g,← contact_unit a,← contact_unit b,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp only [amplitude,map_mul]; ring

def outgoing (ρ : Table Box) (a b : Bool) : Table Output := fun u v =>
  ∑ i, ∑ j, ρ i j * (amplitude a b i u * conj (amplitude a b j v))

theorem transfer_law (a b : Bool) (i : Box) (u : Output) (h : amplitude a b i u ≠ 0) :
    whole i = finalEnergy u := by
  rw [local_total,finalEnergy]
  exact congrArg₂ (· + ·) (preserves a _ _ (left_ne_zero_of_mul h))
    (preserves b _ _ (right_ne_zero_of_mul h))

theorem after_stationary {ρ : Table Box} (h : Invariant whole ρ) (a b : Bool) :
    Invariant finalEnergy (outgoing ρ a b) := by
  intro u v ne
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases e : amplitude a b i u = 0
  · rw [e,zero_mul,mul_zero]
  by_cases f : amplitude a b j v = 0
  · rw [f,map_zero,mul_zero,mul_zero]
  rw [h i j (by rw [transfer_law _ _ _ _ e,transfer_law _ _ _ _ f]; exact ne),zero_mul]

/-- All surviving sensor and meter registers are ignored. -/
def recorded (ρ : Table Box) (a b r s : Bool) :=
  ∑ k : Pair, ∑ l : Pair, outgoing ρ a b ((k,r),(l,s)) ((k,r),(l,s))

theorem records_born (ρ : Table Box) (a b r s : Bool) :
    recorded ρ a b r s = count ρ a b r s := by
  simp only [recorded,outgoing]
  have sw {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (f : A → B → C → D → ℂ) :
      (∑ k, ∑ l, ∑ i, ∑ j, f k l i j) = ∑ i, ∑ j, ∑ k, ∑ l, f k l i j := by
    have p := sum_comm (s := univ) (t := univ)
      (f := fun (x : A × B) (y : C × D) => f x.1 x.2 y.1 y.2)
    simp only [Fintype.sum_prod_type] at p
    exact p
  rw [sw,count,weight]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have k :
      (∑ k : Pair, ∑ l : Pair, ρ i j *
        (amplitude a b i ((k,r),(l,s)) * conj (amplitude a b j ((k,r),(l,s))))) =
      ρ i j * ((turn a i.1.1 * conj (turn a j.1.1) * meter r (alice j) (alice i)) *
      (turn b i.1.2 * conj (turn b j.1.2) * meter s (bob j) (bob i))) := by
    change _ = ρ i j * ((turn a (alice i).1 * conj (turn a (alice j).1) * _) *
      (turn b (bob i).1 * conj (turn b (bob j).1) * _))
    rw [← pointer_effect,← pointer_effect,sum_mul,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun l _ => by simp only [amplitude,map_mul]; ring
  rw [k]
  simp only [set,phase,detector,map_mul]
  ring

end ClockNetwork.Intervene.PairTest
