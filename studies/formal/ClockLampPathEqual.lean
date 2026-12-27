import Formal.ClockLampPathPair

/-!
A three-block sign test for exact equality of the two
success probabilities on a common schedule. If the two
positive end blocks carry the same total contrast, each
of the opposite cuts gets half the full advantage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}

theorem balanced {g : A → Fin 3} {x : A → ℝ} (t : ∑ i, x i = 0)
    (e : collect g x 0 = collect g x 2)
    (s : ∀ i, if g i = 1 then x i ≤ 0 else 0 ≤ x i) :
    path (collect g x) 0 = amount x/2 ∧ path (collect g x) 1 = -(amount x/2) := by
  have a : amount x = collect g x 0 + collect g x 2 := by
    rw [← rises t,LampProfile.collect,LampProfile.collect,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have m := s i
    generalize g i = k at m ⊢
    fin_cases k <;> norm_num [rise] at m ⊢ <;> simp [m]
  have l := (preserves g x).trans t
  rw [Fin.sum_univ_three] at l
  unfold path
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  simp +decide
  constructor <;> linarith only [a,e,l]

end ClockNetwork.LampPath
