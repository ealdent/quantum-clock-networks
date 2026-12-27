import Formal.ClockEpochSwap

/-!
Shift both inputs by a single unknown time. Exchanging
their ports negates the signed delay and changes the
origin. Consequently the averaged signed density
difference changes sign under that same exchange.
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

def delta (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :=
  twins F ρ 0 s true - twins F ρ 0 s false
def residual (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) := pinch (gather F) (delta F ρ s)

omit [Fintype Z] in
theorem pair_time (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) :
    shifted (gather F) (twins F ρ 0 s f) t = twins F ρ t s f := by
  rw [ExchangeRead.shifted,← collective,← twin_rotate,origin,add_zero]

omit [Fintype Z] in
theorem swapped (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) :
    reflect (twins F ρ t s f) = twins F ρ (t + ToneRead.signed f s) s (!f) := by
  have b : t + ToneRead.signed f s + ToneRead.signed (!f) s = t := by
    cases f <;> simp [ToneRead.signed]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [reflect,twins,b,Matrix.kroneckerMap_apply]
  exact mul_comm ..

omit [Fintype Z] in
theorem project_swap (F : Z → ℝ) (ρ : Mat (Z × Z)) :
    reflect (pinch (gather F) ρ) = pinch (gather F) (reflect ρ) := by
  ext x y
  have p : ∀ x, gather F x.swap = gather F x := fun _ => add_comm ..
  simp only [reflect,pinch,p]

omit [Fintype Z] in
theorem opposite (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :
    reflect (residual F ρ s) = -residual F ρ s := by
  have k : ∀ f, pinch (gather F) (reflect (twins F ρ 0 s f)) =
      pinch (gather F) (twins F ρ 0 s (!f)) := by
    intro f;rw [swapped,← pair_time,erase]
  have d : ∀ u v : Mat (Z × Z), pinch (gather F) (u-v) =
      pinch (gather F) u - pinch (gather F) v := by
    intro u v;ext x y
    simp [pinch];split <;> simp
  have r : ∀ u v : Mat (Z × Z), reflect (u-v) = reflect u - reflect v := by
    intro u v;rfl
  rw [residual,delta,project_swap,r,d,d,k,k,neg_sub];rfl

open scoped ComplexOrder in
theorem symmetric_delta (F : Z → ℝ) (h : State ρ) (s : ℝ) :
    (delta F ρ s).IsHermitian :=
  (prepared h F 0 s true).positive.isHermitian.sub
    (prepared h F 0 s false).positive.isHermitian

theorem value_diff (M : Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) :
    ExchangeRead.fair M F ρ t s =
      (1 + BinaryStates.probability M (shifted (gather F) (delta F ρ s) t))/2 := by
  rw [delta,linear,pair_time,pair_time,difference]
  simp only [ExchangeRead.fair,win,Bool.false_eq_true,if_true,if_false]
  ring

end ClockNetwork.Epoch
