import Formal.ClockTrialsResult
import Formal.ClockOnsetFrequencies

/-!
Compute the coefficients directly from a spectral resolution
of the generator. One signed frequency can receive several
matrix elements, including contributions from degeneracies.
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

def gap (E : Z → ℝ) (a : ℝ) (k : Z × Z) := a*(E k.1-E k.2)

def entry (j : J) (k : Z × Z) :=
  dot (B.part k.1 (u j)) (M j (B.part k.2 (u j)))

def line (j : J) (x : ℝ) :=
  ∑ k : Z × Z with gap E a k = x, entry B u M j k

def response (j : J) (s : ℝ) := mean (M j) (flow B a b s (u j))

theorem series (m : ∀ j, Effect (M j)) (l : ∀ i k, a*(E i-E k) ∈ Λ) (j : J) (s : ℝ) :
    (response B a b u M j s:ℂ) = Onset.signal Λ id (line B a u M j) s := by
  let g (k : Z × Z) := entry B u M j k * rotation (gap E a k) s
  have y : ∑ k, g k = Onset.signal Λ id (line B a u M j) s := by
    have f : ∀ k ∈ univ, gap E a k ∈ Λ := fun k _ => l k.1 k.2
    rw [← sum_fiberwise_of_maps_to f g,Onset.signal]
    refine sum_congr rfl fun x _ => ?_
    rw [line,sum_mul]
    exact sum_congr rfl fun k v => by dsimp only [g,id]; rw [(mem_filter.mp v).2]
  rw [← y,Fintype.sum_prod_type,response,Onset.real_form (m j).herm]
  let ν (i : Z) := -(b+a*E i)
  let v (i : Z) := B.part i (u j)
  have q : flow B a b s (u j) = Onset.vector ν v s := by
    simp only [Stationary.flow,LinearMap.sum_apply,LinearMap.smul_apply,Onset.vector,ν,v]
  rw [q,Onset.expansion]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  have h : ν k - ν i = gap E a (i,k) := by unfold ν gap; dsimp; ring
  rw [h]
  rfl

theorem normalized (z : SymmetricOp K) (m : ∀ j, Effect (M j))
    (v : ∀ j, weight (u j) = 1) : Valid (response B a b u M) := by
  intro j s
  exact ⟨(m j).lower _,((m j).upper _).trans_eq (by rw [constant_weight B _ _ z,v])⟩

end ClockNetwork.ClockTrials
