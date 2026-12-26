import Formal.ClockWitnessSilence

/-!
For nonzero spacing and perfect agreement, sharp additive
energy leaves the memory in the same energy eigenvector
at every tick. Conversely every such memory works.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable {F : Operator (X × X)} {A B : Family (ZMod d) X} {E δ : ℝ}
variable (f : Ladder F A B E δ) (p : δ ≠ 0)
variable (H : Operator Y) (e : ℝ) (w : Tags d Y)

include f p
theorem exact_iff :
    Eigen (joined F H) (E+e) (state A B w) ↔
      ∃ v, Eigen H e v ∧ ∀ t, w t = amp d • v := by
  rw [← error_zero,variance _ _ _ _ _ f]
  constructor
  · intro h
    have m := memory_nonnegative H e w
    have n := mul_nonneg (sq_nonneg δ) (penalty_nn w)
    have k : penalty w = 0 := (mul_eq_zero.mp (show δ^2 * penalty w = 0 by
      linarith only [h,n,m])).resolve_left (pow_ne_zero _ p)
    refine ⟨change w 0,?_,constant_tag w k⟩
    have b : memoryError H e (change w) = 0 := by
      rw [error_mass];linarith only [m,n,h]
    rw [← error_zero]
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => error_nn H e (change w i))).mp
      b 0 (mem_univ _)
  rintro ⟨v,g,z⟩
  rw [(zero_iff w).mpr ⟨v,z⟩,mul_zero,add_zero]
  apply sum_eq_zero
  intro i _
  rw [z,error_scale,(error_zero H e v).mpr g,mul_zero]

omit p in
theorem cost_bound :
    δ^2 * penalty w ≤ error (joined F H) (E+e) (state A B w) := by
  rw [variance _ _ _ _ _ f]
  exact le_add_of_nonneg_left (memory_nonnegative ..)

theorem independent (h : Eigen (joined F H) (E+e) (state A B w)) :
    ∃ v, Eigen H e v ∧ ∀ z, state A B w z = shared A B z.1 * v z.2 := by
  obtain ⟨v,g,r⟩ := (exact_iff f p H e w).mp h
  refine ⟨v,g,fun z => ?_⟩
  rw [← time_decomposition,shared,expand,sum_mul]
  change (∑ t, w t z.2 * (matched A B).vec t z.1) = _
  refine sum_congr rfl fun t _ => ?_
  rw [r,Pi.smul_apply,smul_eq_mul,matched]
  ring

end ClockNetwork.Witness
