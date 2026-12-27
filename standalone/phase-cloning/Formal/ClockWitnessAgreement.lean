import Formal.ClockWitnessSupport
import Formal.ClockWitnessSharp

/-!
Allow an arbitrary pure state on both clocks and a third system.
The observed agreement probability determines whether the state
admits the matched-time form, including the unobserved memory.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (u : (X × X) × Y → ℂ)

def slice (y : Y) (x : X × X) := u (x,y)
def success := ∑ y, agreement (direct A) (inverse B) (slice u y)
def tags := extract (matched A B) u

theorem slices : ∑ y, weight (slice u y) = weight u := by
  unfold weight
  rw [Fintype.sum_prod_type,sum_comm];rfl

theorem upper : success A B u ≤ weight u := by
  rw [← slices]
  exact sum_le_sum fun _ _ => no_gain ..

theorem all_match :
    success A B u = weight u ↔
      ∀ y, agreement (direct A) (inverse B) (slice u y) = weight (slice u y) := by
  rw [← slices,success,← sub_eq_zero,← sum_sub_distrib,
    sum_eq_zero_iff_of_nonpos (fun _ _ => sub_nonpos.mpr (no_gain ..))]
  simp [sub_eq_zero]

theorem in_time (hd : 1 < d) :
    success A B u = weight u ↔ u = state A B (tags A B u) := by
  rw [all_match]
  simp only [support _ _ _ hd]
  exact ⟨fun h => funext fun z => congrFun (h z.2) z.1,
    fun h y => funext fun x => congrFun h (x,y)⟩

theorem success_state (hd : 1 < d) (w : Tags d Y) :
    success A B (state A B w) = mass w := by
  rw [← state_mass A B w,in_time _ _ _ hd,tags,state,extracted];rfl

theorem agrees_iff (hd : 1 < d) :
    success A B u = weight u ↔ ∃ w, u = state A B w := by
  refine ⟨fun h => ⟨_,(in_time _ _ _ hd).mp h⟩,?_⟩
  rintro ⟨w,rfl⟩
  rw [success_state A B hd,state_mass]

end ClockNetwork.Witness
