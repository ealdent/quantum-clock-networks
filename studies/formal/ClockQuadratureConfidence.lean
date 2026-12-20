import Formal.ClockQuadratureSign

/-!
The operational protocol uses independent trials of
five fixed settings. The same area computation works
for all phases, baselines and nonzero magnitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}

theorem valid_click {M : Operator (X × Y)} (h : State ρ) (p : Effect M) (A : X → ℝ)
    (s : ℝ) : clicks M ρ A s ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨v,rfl,e⟩ := trace_ensemble h
  rw [clicks,EnergyShell.integrate]
  refine ⟨sum_nonneg fun _ _ => mul_nonneg zero_le_one (p.lower _),?_⟩
  apply le_trans _ e.le
  refine sum_le_sum fun i _ => ?_
  rw [one_mul]
  apply (p.upper _).trans_eq
  simp [weight,delay,Complex.normSq_eq_norm_sq,ToneRead.unit]

theorem valid (h : State ρ) (d : Transition A B ρ i j) :
    Valid (readings A ρ i j) :=
  fun b t => valid_click h (Storage.yes_effect (legal d b).1) A t

theorem reliable (h : State ρ) (d : Transition A B ρ i j) :
    Reliable (oriented (readings A ρ i j)) Prod.snd (settings (gap A i j)) := by
  apply ClockTrials.stable (ClockTrials.valid (valid h d))
  rw [exact_curve _ h]
  exact stable (nonzero d) _ d.1

theorem trials (h : State ρ) (d : Transition A B ρ i j)
    {n : ℕ} (k : 0 < n) (t : ℝ) (f : Bool) :
    1-10*exp (-2*n*(‖ρ i j‖/4)^2) ≤
      run (settings (gap A i j)) decideSign n (oriented (readings A ρ i j) (t,f)) f := by
  have v := ClockTrials.valid (valid h d) (t,f)
  rw [exact_curve _ h] at v ⊢
  have e := success (settings (gap A i j)) decideSign v k
    (div_pos (norm_pos_iff.mpr d.1) (show (0:ℝ) < 4 by norm_num)) f
    (fun _ a => correct (nonzero d) d.1 a) univ.toList 0 (by simp)
  apply le_trans _ e
  rw [length_toList,card_univ,Fintype.card_fin]
  push_cast
  exact le_of_eq (by ring)

end ClockNetwork.Quadrature
