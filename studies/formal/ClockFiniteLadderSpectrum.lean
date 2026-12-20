import Formal.ClockFiniteLadderCost

/-!
The normalized staircase and its complement have the
same width as the original pair and their common occupied
sector is unchanged. All local levels are integer multiples
of the reciprocal of the displayed denominator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteLadder
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}


def OnGrid (A : Fin d → ℝ) (D : ℕ) := ∀ i, ∃ k : ℕ, (D:ℝ)*A i = k

def denominator (d b K : ℕ) := b^(d-1) + (d-1)*(K*b^d) - 1

theorem scale_eq {o l : Fin d} (y : o.val = 0) (z : l.val+1 = d) :
    grid b K o l = denominator d b K := by
  have e : l.val = d-1 := by omega
  simp [grid,denominator,label,scale,e,y]

theorem range {o l : Fin d} (y : o.val = 0) (z : l.val+1 = d) (i : Fin d) :
    i ∈ Set.Icc o l := by
  change o.val ≤ i.val ∧ i.val ≤ l.val
  omega

theorem pair (p : 0 < K) (g : 1 < b) {o l : Fin d}
    (y : o.val = 0) (z : l.val+1 = d) (h : o < l) :
    Ladder (leftLevel b K o l) (rightLevel b K o l) (2 / (K:ℝ)) := by
  have v := strict d p g
  have e := endpoints (v h)
  have a : (l.val:ℝ)+1 = d := by exact_mod_cast z
  have q : rightLevel b K o l = (fun i => (d:ℝ)-1-leftLevel b K o l i) := by
    funext i
    rw [rightLevel,show (d:ℝ)-1 = l.val by linarith]
  rw [q]
  refine BandDetune.complement (ordered (by omega) v h) y z e.1 e.2 ?_
  intro i
  rw [show (2:ℝ)/K=2*(1/K) by ring]
  exact BandDetune.restored y (near p g) v h (range y z i)

theorem rational (p : 0 < K) (g : 1 < b) {o l : Fin d}
    (y : o.val = 0) (z : l.val+1 = d) (h : o < l) :
    0 < denominator d b K ∧
    OnGrid (leftLevel b K o l) (denominator d b K) ∧
    OnGrid (rightLevel b K o l) (denominator d b K) := by
  have a := mesh p g h (range y z)
  rw [scale_eq y z] at a
  exact ⟨a.1,fun i => by obtain ⟨x,_,v,_⟩ := a.2 i;exact ⟨x,v⟩,
    fun i => by obtain ⟨_,w,_,v⟩ := a.2 i;exact ⟨w,v⟩⟩

end ClockNetwork.FiniteLadder
