import Formal.ClockInterveneMenuProjection

/-! Two independent maximally entangled sources become one matched pair across the laboratories. The uniformly weighted vector has one term per local clock and meter configuration, with no sign convention on the energies. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
def grid (h : A → ℝ) (k : B → ℝ) : Laws A A B B := ⟨h,h,k,k⟩

variable [Fintype X]

def signal (X : Type) [Fintype X] := outer (wavePair (I := X))

theorem coordinate (i j : Duo X) :
    signal X i j = if i.1 = i.2 ∧ j.1 = j.2 then (Fintype.card X:ℂ)⁻¹ else 0 := by
  by_cases a : i.1 = i.2 <;> by_cases b : j.1 = j.2 <;>
    simp [signal,outer,wavePair,a,b,norm_amp]

theorem valid [Nonempty X] : State (signal X) := pair_valid

variable [Fintype A] [Fintype B]

theorem independent : signal (A × B) = arrange (tensor (signal A) (signal B)) := by
  funext i j
  simp only [coordinate,arrange,tensor,withProgram,order,Equiv.coe_fn_mk,Fintype.card_prod,
    Nat.cast_mul,mul_inv,Prod.ext_iff]
  split_ifs <;> first | tauto | simp

theorem physical [Nonempty A] [Nonempty B] :
    State (signal (A × B)) ∧ Menu.separateInputs (signal (A × B)) :=
  ⟨valid,_,_,valid,valid,independent⟩

def allowed (h : A → ℝ) (k : B → ℝ) (R : Table (Duo (A × B))) :=
  State R ∧ Menu.separateInputs R ∧ Invariant (first (sumLaw h k)) R

def controls (h : A → ℝ) (k : B → ℝ) (α : ℝ) (E : Table (Duo (A × B))) :=
  ∀ R, allowed h k R → (weight R E).re ≤ α

def diagonalLimit (α : ℝ) (E : Table X) := ∀ x, (E x x).re ≤ α

variable [DecidableEq X]

theorem pin (i : X) : State (diagAt i) := by
  refine ⟨?_,diagAt_pos i⟩
  simp [total,diagAt]

omit [Fintype X] in
theorem pin_fixed (G : X → ℝ) (i : X) : Invariant G (diagAt i) := by
  intro u v n
  exact if_neg (by rintro ⟨rfl,rfl⟩; exact n rfl)

theorem point (h : A → ℝ) (k : B → ℝ) (i : Duo (A × B)) : allowed h k (diagAt i) := by
  refine ⟨pin _,⟨_,_,pin (order i).1,pin (order i).2,?_⟩,pin_fixed _ _⟩
  funext u v
  have e (a : Duo (A × B)) : a = i ↔
      (order a).1 = (order i).1 ∧ (order a).2 = (order i).2 :=
    order.injective.eq_iff.symm.trans Prod.ext_iff
  simp only [arrange,tensor,withProgram,diagAt,e u,e v]
  split_ifs <;> first | tauto | simp

theorem pointwise {h : A → ℝ} {k : B → ℝ} {α : ℝ} {E : Table (Duo (A × B))}
    (u : controls h k α E) : diagonalLimit α E := by
  intro i
  simpa [weight,diagAt,ite_and] using u _ (point h k i)

end Frontier

end ClockNetwork.Intervene.Visibility
