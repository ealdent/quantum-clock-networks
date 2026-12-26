import Formal.ClockInterveneOutcomes
import Formal.ClockInterveneScreen

/-! Two internal zero-energy control registers. Either may be read in its label basis, or left coherent until the answers have been supplied. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
/-- True dephases the label. Both settings of this flag use the same
zero Hamiltonian. Its integer label here is only a basis index. -/
def coin (m : ℕ) (read : Bool) : Table (Fin m) :=
  let a := outer (fun _ : Fin m => amp (Fin m))
  if read then cut (fun i : Fin m => (i.val:ℝ)) a else a

def commands (m : ℕ) (l r : Bool) := tensor (coin m l) (coin m r)

def prepare (m : ℕ) (l r : Bool) (ρ : Table A) := tensor (commands m l r) ρ

def portion (m : ℕ) : ℝ := (Fintype.card (Question m) : ℝ)⁻¹

def block (R : Table (Question m × A)) (q : Question m) : Table A :=
  fun x y => R (q,x) (q,y)

/-- Independence of the inspected label and *the entire input*.
No constraint is placed on off-diagonal blocks between labels. -/
def Fresh (R : Table (Question m × A)) (ρ : Table A) :=
  ∀ q x y, block R q x y = (portion m : ℂ) * ρ x y

theorem honest [NeZero m] (l : Bool) : State (coin m l) := by
  have v : State (outer (fun _ : Fin m => amp (Fin m))) := by
    apply outer_state
    simp [norm_amp,NeZero.ne]
  cases l
  · exact v
  exact cut_state _ v

theorem separate [NeZero m] (l r : Bool) :
    State (commands m l r) ∧ Independent (commands m l r) :=
  ⟨tensor_state (honest l) (honest r),prepared (honest l) (honest r)⟩

theorem prepared_state [Fintype A] [NeZero m] (l r : Bool)
    {ρ : Table A} (s : State ρ) :
    State (prepare m l r ρ) ∧ Independent (prepare m l r ρ) :=
  ⟨tensor_state (separate l r).1 s,prepared (separate l r).1 s⟩

theorem diagonal (read : Bool) (i : Fin m) :
    coin m read i i = (m:ℂ)⁻¹ := by
  cases read <;> simp [coin,cut,outer,norm_amp]

theorem fresh (m : ℕ) (l r : Bool) (ρ : Table A) :
    Fresh (prepare m l r ρ) ρ := by
  intro q x y
  simp [prepare,commands,block,tensor,withProgram,diagonal,portion,Question]

theorem portion_eq (m : ℕ) : portion m = (m:ℝ)⁻¹ * (m:ℝ)⁻¹ := by
  simp [portion,Question]

theorem portion_pos [NeZero m] : 0 < portion m := by
  have e := NeZero.pos m
  rw [portion_eq]
  positivity

def ignoreLabel (L : A → ℝ) (x : Question m × A) := L x.2

/-- Only the diagonal label blocks are needed for this direction. -/
theorem source_fixed [NeZero m] {L : A → ℝ} {R : Table (Question m × A)}
    {ρ : Table A} (f : Fresh R ρ) (h : Invariant (ignoreLabel L) R) :
    Invariant L ρ := by
  intro x y e
  have p : (portion m : ℂ) ≠ 0 := ofReal_ne_zero.mpr portion_pos.ne'
  have q : block R (0,0) x y = 0 := h ((0,0),x) ((0,0),y) e
  rw [f] at q
  exact (mul_eq_zero.mp q).resolve_left p

theorem include_coins (m : ℕ) (l r : Bool) {L : A → ℝ} {ρ : Table A}
    (s : Invariant L ρ) : Invariant (ignoreLabel L) (prepare m l r ρ) := by
  intro x y e
  simp only [prepare,tensor,withProgram,s x.2 y.2 e,mul_zero]

end Internal
end Decision

end ClockNetwork.Intervene.Visibility
