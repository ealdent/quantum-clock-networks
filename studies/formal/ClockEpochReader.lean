import Formal.ClockEpochOpposite

/-!
The signed spectral measurement is stationary in the
unknown origin and gives exactly the same success rate
in both directions. For stationary sources it separately
conserves the energy of each copy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def detector (F : Z → ℝ) (h : State ρ) (s : ℝ) :=
  best (gather F) (symmetric_delta F h s)

def result (F : Z → ℝ) (h : State ρ) (s : ℝ) :=
  (1+peak (gather F) (symmetric_delta F h s))/2

def Admissible (H F : Z → ℝ) (M : Operator (Z × Z)) :=
  Commute (law (fun x => H x.1)) (mat M) ∧
  Commute (law (fun x => H x.2)) (mat M) ∧
  Commute (law (gather F)) (mat M)

omit [Fintype Z] in
theorem fixed_delta (a : ExchangeRead.Stationary H ρ) (F : Z → ℝ) (s : ℝ) :
    ExchangeRead.Stationary (fun x => H x.1) (delta F ρ s) ∧
    ExchangeRead.Stationary (fun x => H x.2) (delta F ρ s) := by
  have v : ∀ x y, delta F ρ s x y ≠ 0 → H x.1 = H y.1 ∧ H x.2 = H y.2 := by
    intro x y g
    by_cases k : twins F ρ 0 s true x y = 0
    · rw [delta,Matrix.sub_apply,k,zero_sub,neg_ne_zero] at g
      exact cross_equal a F 0 s false _ _ g
    exact cross_equal a F 0 s true _ _ k
  exact ⟨fun _ _ g => (v _ _ g).1,fun _ _ g => (v _ _ g).2⟩

theorem legal (h : State ρ) (a : ExchangeRead.Stationary H ρ) (F : Z → ℝ) (s : ℝ) :
    Effect (detector F h s) ∧ Admissible H F (detector F h s) := by
  have p := optimal (gather F) (symmetric_delta F h s) 0
  obtain ⟨x,y⟩ := fixed_delta a F s
  exact ⟨p.1,conserved _ _ x,conserved _ _ y,p.2.1⟩

theorem stable (h : State ρ) (F : Z → ℝ) (s t u : ℝ) (f : Bool) :
    BinaryStates.probability (detector F h s) (twins F ρ t s f) =
    BinaryStates.probability (detector F h s) (twins F ρ u s f) := by
  have k := (optimal (gather F) (symmetric_delta F h s) 0).2.1
  rw [← pair_time F ρ t,← pair_time F ρ u,detector,held k,held k]

theorem fair_signs (h : State ρ) (F : Z → ℝ) (s t : ℝ) :
    win (detector F h s) F ρ t s true = win (detector F h s) F ρ t s false := by
  have r : (flip : Operator (Z × Z)) * detector F h s * flip = 1-detector F h s :=
    flips (herm _ (symmetric_delta F h s)) (opposite F ρ s)
  have p := move_flip (detector F h s) (twins F ρ t s false)
  rw [swapped,r,other (prepared h _ _ _ _),stable h F s _ t] at p
  exact p

theorem wins (h : State ρ) (F : Z → ℝ) (s t : ℝ) (f : Bool) :
    win (detector F h s) F ρ t s f = result F h s := by
  have e := value_diff (detector F h s) F ρ t s
  rw [detector,(optimal (gather F) (symmetric_delta F h s) t).2.2.1 t] at e
  change ExchangeRead.fair (detector F h s) _ _ _ _ = result F h s at e
  rw [ExchangeRead.fair,fair_signs] at e
  cases f
  · linarith
  rw [fair_signs];linarith

end ClockNetwork.Epoch
