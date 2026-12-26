import Formal.ClockInterveneMenuTwo
import Formal.ClockInterveneTranscript

/-! The locally visible block controls every adaptive record with operations and final effects respecting each observer's energy. Global stationarity can coexist with coherences invisible to both observers. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
def west (H : A → ℝ) (z : A × B) := H z.1
def east (K : B → ℝ) (z : A × B) := K z.2

def view (H : A → ℝ) (K : B → ℝ) (R : Table (A × B)) :=
  cut (west H) (cut (east K) R)

def accessible (H : A → ℝ) (K : B → ℝ) (E : Table (A × B)) :=
  Invariant (west H) E ∧ Invariant (east K) E

variable {H : A → ℝ} {K : B → ℝ}

theorem shown (H : A → ℝ) (K : B → ℝ) (R : Table (A × B)) (x y : A × B) :
    view H K R x y =
      if H x.1 = H y.1 ∧ K x.2 = K y.2 then R x y else 0 := by
  simp [view,cut,west,east,ite_and]

theorem same_block {R S : Table (A × B)} :
    view H K R = view H K S ↔
    ∀ x y, H x.1 = H y.1 → K x.2 = K y.2 → R x y = S x y := by
  constructor
  · intro h x y a b
    simpa only [shown,a,b,and_self,if_true] using congrFun (congrFun h x) y
  intro h
  funext x y
  rw [shown,shown]
  split
  · exact h x y (by tauto) (by tauto)
  rfl

theorem remove (H : A → ℝ) (K : B → ℝ) (R : Table (A × B)) :
    view H K (cut (sumLaw H K) R) = view H K R := by
  apply same_block.mpr
  intro x y a b
  simp [cut,sumLaw,a,b]

theorem joined (H : A → ℝ) (K : B → ℝ) (R : Table (A × B)) :
    Invariant (sumLaw H K) (view H K R) := by
  intro x y n
  rw [shown]
  exact if_neg (fun e => n (by simp [sumLaw,e.1,e.2]))

def localPolicy (H : A → ℝ) (K : B → ℝ) (f : Policy (A × B) O) :=
  ∀ pre o, Respects (west H) (f pre o) ∧ Respects (east K) (f pre o)

theorem shifted [Fintype A] [Fintype B] [Fintype X] (f : X → Table (A × B))
    (h k : X → ℝ) (p : ∀ a x y, f a x y ≠ 0 → H x.1 - H y.1 = h a)
    (q : ∀ a x y, f a x y ≠ 0 → K x.2 - K y.2 = k a) :
    Respects (west H) (branch f) ∧ Respects (east K) (branch f) :=
  ⟨shift_branch f h p,shift_branch f k q⟩

theorem commute {f : Policy (A × B) O} (hf : localPolicy H K f)
    (pre : List O) (path : List O) (R : Table (A × B)) :
    route f pre (view H K R) path = view H K (route f pre R path) := by
  rw [view,all_paths f (fun a b => (hf a b).1),all_paths f (fun a b => (hf a b).2)]
  rfl

variable [Fintype A] [Fintype B]

theorem visible_weight {E : Table (A × B)} (e : accessible H K E) (R : Table (A × B)) :
    weight (view H K R) E = weight R E := by
  rw [view,invariant_read e.1,invariant_read e.2]

theorem full_path {R S : Table (A × B)} (e : view H K R = view H K S)
    {f : Policy (A × B) O} (hf : localPolicy H K f) (path : List O)
    {E : Table (A × B)} (k : accessible H K E) :
    weight (route f [] R path) E = weight (route f [] S path) E := by
  rw [← visible_weight k,← commute hf,e,commute hf,visible_weight k]
end Menu

end ClockNetwork.Intervene.Visibility
