import Formal.ClockProductField

/-!
An energy rule on the full register space. It is a change of basis
of the original law with two local preparation fields. Determine all
minimizers, with no assumption of a preferred bare ground state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

variable (M : Experiment X) (H : Law X) (L R : Ket Label)
def energy (w : Joint X) := bare L R (dress M w) H
def recorded (u : Vector X) := dress M (preparation L R u)
variable (w : Joint X) (u : Vector X)

theorem nonneg : 0 ≤ energy M H L R w := bare_nn ..

theorem separate : energy M H L R w = core (dress M w) H +
    (field L (left M.A w) + field R (left M.B (reflect w))) := by
  rw [energy,bare,first_only,second_only]

theorem mass_law : total (recorded M L R u) = weight u := by
  rw [recorded,unitary,mass_prepared]

theorem zero : energy M H L R w = 0 ↔ ∃ z, H.value z = 0 ∧ w = recorded M L R z := by
  rw [energy,bare_ground]
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  constructor
  · intro k
    rw [recorded,← k,recover]
  intro k
  rw [k,recorded,recover]

theorem ground : (total w = 1 ∧ energy M H L R w = 0) ↔
    ∃ z, weight z = 1 ∧ H.value z = 0 ∧ w = recorded M L R z := by
  rw [zero]
  constructor
  · rintro ⟨k,z,p,rfl⟩
    exact ⟨z,(mass_law M L R z).symm.trans k,p,rfl⟩
  rintro ⟨z,t,p,rfl⟩
  exact ⟨(mass_law M L R z).trans t,z,p,rfl⟩

theorem same_system (p : H.value u = 0) :
    energy M H L R (recorded M L R u) = 0 :=
  (zero ..).mpr ⟨u,p,rfl⟩

open Token Circle OrderBell
variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

def ringLaw (e : (n : ZMod q) ≠ 0) : Law (StateSpace n q) where
  value := Wall.energy (fixed (graph n))
  nn := Wall.nonneg _ e
  closed := by
    intro z h a
    obtain ⟨k,p⟩ := (Wall.zero _ e z).mp h
    apply (Wall.zero _ e _).mpr
    constructor
    · intro x d; simp [k x d]
    intro x y d
    simp only [Pi.smul_apply,p _ _ d]

end ClockNetwork.Notebook
