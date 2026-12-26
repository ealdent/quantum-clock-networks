import Formal.ClockInterveneHarmonic

/-! Product of two Bell pairs. The two inputs to Alice's comparison
come from separate sources, as do the two inputs to Bob's. A fixed
row or column of the experiment has a stationary explanation. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def outer {X : Type} (f : X → ℂ) (i j : X) := f i * conj (f j)

theorem outer_state {X : Type} [Fintype X] (f : X → ℂ)
    (h : ∑ i, f i * conj (f i) = 1) : State (outer f) := by
  refine ⟨h,Unit,inferInstance,fun i _ => f i,?_⟩
  intro i j
  simp [outer]

/-- For d=false use 00 and 11. For d=true use 01 and 10.
The bit k selects the relative sign. -/
def bell (d k : Bool) (p : Pair) : ℂ :=
  if (p.1 ^^ p.2) = d then scale * sgn (p.1 && k) else 0
def pairDM (d k : Bool) := outer (bell d k)
def twins (d k : Bool) := tensor (pairDM d k) (pairDM d false)
def target := twins false false
def rival (k : Bool) := twins true k

theorem pair_state (d k : Bool) : State (pairDM d k) := by
  apply outer_state
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases d <;> cases k <;> norm_num [bell,sgn,scale_real,scale_sq]

theorem twin_state (d k : Bool) : State (twins d k) :=
  tensor_state (pair_state _ _) (pair_state _ _)

theorem twin_product (d k : Bool) : Independent (twins d k) :=
  prepared (pair_state _ _) (pair_state _ _)

theorem odd_stationary (k : Bool) : Invariant energy (pairDM true k) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [energy,sumLaw,charge,pairDM,outer,bell] at *

theorem rival_stationary (k : Bool) : Invariant whole (rival k) :=
  tensor_fixed (odd_stationary k) (odd_stationary false)

theorem twin_balanced (d k : Bool) : Balanced (twins d k) := by
  intro i j m
  have a := left_ne_zero_of_mul m
  change bell d k i.1 * conj (bell d k j.1) ≠ 0 at a
  have g : (i.1.1 ^^ i.1.2) = d := by
    by_contra h
    simp [bell,h] at a
  have h : (j.1.1 ^^ j.1.2) = d := by
    by_contra h
    simp [bell,h] at a
  have t : ∀ x y z w : Bool, (x ^^ y) = (z ^^ w) → (x = z ↔ y = w) := by decide
  exact t _ _ _ _ (g.trans h.symm)

theorem twin_signal (d k : Bool) (x : Pair) :
    signal (twins d k) x = if (x.1 ^^ x.2) = d then sgn k / 4 else 0 := by
  rcases x with ⟨a,b⟩
  cases d <;> cases k <;> cases a <;> cases b <;>
    norm_num [signal,slot,twins,tensor,withProgram,pairDM,outer,bell,flip,sgn,
      scale_real,scale_sq]

def wave (d k a b : Bool) : ℂ :=
  if a = b then sgn (k ^^ (a && !d))/2 else 0

theorem twin_fringe (d k a b : Bool) :
    fringe (set a b (twins d k)) = wave d k a b := by
  rw [four_terms]
  simp only [twin_signal]
  cases d <;> cases k <;> cases a <;> cases b <;>
    norm_num [wave,turn,sgn,low,high,up,down]

theorem twin_count (d k a b r s : Bool) :
    count (twins d k) a b r s = (1 + sgn r * sgn s * wave d k a b)/4 := by
  rw [count_formula (twin_state d k) (twin_balanced d k),twin_fringe]

theorem twin_rate (d k a b : Bool) :
    rate (set a b (twins d k)) = (1 + (wave d k a b).re)/2 := by
  rw [rate_formula (set_state (twin_state d k) a b),twin_fringe]

end ClockNetwork.Intervene.PairTest
