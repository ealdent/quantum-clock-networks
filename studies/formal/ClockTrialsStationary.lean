import Formal.ClockTrialsTransitions

/-!
Counter-mark the energy bands once. The channel menu uses
stationary states, conserved binary settings and independent
fresh samples, with no postselection. All times here index
settings of a joint detector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

open Stationary
variable {X Z J : Type} [Fintype X] [Fintype Z] {K F : Operator X} {E : Z → ℝ}
variable (B : Bands K E) (a b : ℝ) (u : J → X → ℂ) (M : J → Operator X)
variable {Λ : Finset ℝ} {N : ℕ} {W : ℝ}
variable [Fintype J] (e : J → ℝ)
variable (f : SymmetricOp F) (z : SymmetricOp K) (c : Commute F K)
variable (m : ∀ j, Effect (M j)) (g : ∀ j, Commute F (M j))
variable (v : ∀ j, weight (u j) = 1) (k : ∀ j, Eigen F (e j) (u j))

def Experiment (F : Operator X) (Λ : Finset ℝ) (N : ℕ) (W : ℝ) :=
  (∀ j, Eigen (joint F K E a) (e j) (mark B (u j)) ∧ weight (mark B (u j)) = 1) ∧
  ∃ T : J → ℝ → Operator (X × Z),
    (∀ j t, Effect (T j t) ∧ Commute (joint F K E a) (T j t)) ∧
    let p : Table J := fun j t => mean (T j t) (mark B (u j))
    p = response B a b u M ∧ Valid p ∧
      ∃ h : ℝ, 0 < h ∧ (∀ i : Fin N, i.val*h ∈ Set.Ico 0 W) ∧
        Complete p N h (Detects Λ (line B a u M))

include f z c m g v k

theorem stationary (l : ∀ i j, a*(E i-E j) ∈ Λ) (n : Λ.card ≤ N) (d : 0 < W) :
    Experiment B a b u M e F Λ N W := by
  choose T h r t using fun j s => Stationary.setting B a b s f c z (m j) (g j)
  refine ⟨fun j => ⟨Stationary.stationary B a f c (k j),by rw [Stationary.isometry,v]⟩,T,
    fun j s => ⟨h j s,r j s⟩,?_⟩
  have w : (fun j s => mean (T j s) (mark B (u j))) = response B a b u M :=
    funext fun j => funext fun s => t j s _
  dsimp only
  rw [w]
  have p := normalized B a b u M z m v
  exact ⟨rfl,p,short p (series B a b u M m l) n d⟩

theorem physical (d : 0 < W) :
    Experiment B a b u M e F (univ.image (gap E a)) (univ.image (gap E a)).card W :=
  stationary B a b u M e f z c m g v k
    (fun i j => mem_image_of_mem (gap E a) (mem_univ (i,j))) le_rfl d

end ClockNetwork.ClockTrials
