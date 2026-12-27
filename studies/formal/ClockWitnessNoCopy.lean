import Formal.ClockWitnessGuess

/-!
An arbitrary mixture of eigenstates may contain many energies
and arbitrary coherences within each energy. If the two clocks
agree perfectly, no meter on the memory beats chance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable {F : Operator (X × X)} {A B : Family (ZMod d) X} {E δ : ℝ}
variable (f : Ladder F A B E δ) (p : δ ≠ 0)
variable (H : Operator Y) (Q : Meter d Y)

theorem plain_mass (v : Y → ℂ) :
    mass (fun _ : ZMod d => amp d • v) = weight v := by
  rw [← fourier_mass,dc,mass,sum_eq_single (0:ZMod d)]
  · rw [if_pos rfl]
  · exact fun _ _ h => by simp [h,weight]
  simp

include f p
theorem no_copy (hd : 1 < d) (u : (X × X) × Y → ℂ) (r : ℝ)
    (h : Eigen (joined F H) r u) (z : success A B u = weight u) :
    (∃ v, Eigen H (r-E) v ∧ ∀ x, u x = shared A B x.1 * v x.2) ∧
    guess A Q u = weight u / d := by
  obtain ⟨w,rfl⟩ := (agrees_iff A B u hd).mp z
  have h' : Eigen (joined F H) (E+(r-E)) (state A B w) := by rwa [add_sub_cancel]
  refine ⟨independent f p H (r-E) w h',?_⟩
  obtain ⟨v,_,k⟩ := (exact_iff f p H (r-E) w).mp h'
  rw [guess_score,state_mass,funext k,chance,plain_mass]

theorem stationary {I : Type} [Fintype I] (hd : 1 < d)
    (u : I → (X × X) × Y → ℂ) (r : I → ℝ) (h : ∀ i, Eigen (joined F H) (r i) (u i))
    (n : ∑ i, weight (u i) = 1) (z : ∑ i, success A B (u i) = 1) :
    ∑ i, guess A Q (u i) = 1 / d := by
  have a := (sum_eq_zero_iff_of_nonneg (s:=univ)
    (fun i _ => sub_nonneg.mpr (upper A B (u i)))).mp (by rw [sum_sub_distrib,n,z,sub_self])
  rw [← n,sum_div]
  exact sum_congr rfl fun i j =>
    (no_copy f p H Q hd (u i) (r i) (h i) (sub_eq_zero.mp (a i j)).symm).2

end ClockNetwork.Witness
