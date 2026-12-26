import Formal.ClockChallengeRound

/-!
Choose one of the two eigenvectors of a visible gap with probability
one half. Then send one of its two projected parts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Selection
variable (L : Link H P)
theorem endpoints : L.u ≠ 0 ∧ L.v ≠ 0 := by
  constructor
  · intro e
    exact L.visible (by simp [e,dot])
  intro e
  exact L.visible (by simp [e,dot])

theorem mass : 0 < weight L.u ∧ 0 < weight L.v := by
  constructor
  · exact lt_of_le_of_ne (weight_nn L.u) (Ne.symm (mt (weight_zero _).mp (endpoints L).1))
  exact lt_of_le_of_ne (weight_nn L.v) (Ne.symm (mt (weight_zero _).mp (endpoints L).2))

theorem factor_pos : 0 < L.factor := by
  unfold Link.factor
  obtain ⟨a,b⟩ := mass L
  exact div_pos (by positivity) (norm_pos_iff.mpr L.visible)

theorem prob (b : Sharp P) {u : X → ℂ} (w : 0 < weight u) :
    weight (P u)/weight u + weight (u-P u)/weight u = 1 := by
  rw [← add_div,b.split,div_self w.ne']

namespace Reader
variable (D : Reader H Y)
def pair (L : Link H P) := (D.loss P L.u + D.loss P L.v)/2

theorem pair_iv (b : Sharp P) : D.pair L ∈ Set.Icc 0 1 := by
  obtain ⟨p,q⟩ := D.cost L.u b
  obtain ⟨r,s⟩ := D.cost L.v b
  rw [pair]
  constructor <;> linarith

theorem pair_le (b : Sharp P) {ε : ℝ} (e : accurate P D.r D.T ε) :
    D.pair L ≤ ε := by
  obtain ⟨u,v⟩ := endpoints L
  rw [pair]
  linarith only [D.universal L.u b u e,D.universal L.v b v e]
end Reader

end ClockNetwork.Challenge
