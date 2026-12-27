import Formal.ClockFullPeriodBias

/-!
For any homogeneous periodic orbits, missing one residue allows a common shift into the first d positions. A phase match there defeats all measurements on the original schedule.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FullPeriod
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : ℕ → X → ℂ} {U : Mat X} {v : X → ℂ}
variable {d n i j l m : ℕ} {z : ℂ}
variable {k : Fin (d+1)}

def Period (f : ℕ → X → ℂ) (d : ℕ) := ∀ i, f i = f (i%(d+1))
def residue (d : ℕ) (i : ℕ) : Fin (d+1) := ⟨i%(d+1),Nat.mod_lt _ (by omega)⟩

theorem move_gap (a : residue d i ≠ k) :
    (d-k.val+i)%(d+1) < d := by
  have r := Nat.mod_lt (d-k.val+i) (show 0 < d+1 by omega)
  by_contra e
  have w : d-k.val+i ≡ d-k.val+k.val [MOD d+1] := by
    rw [Nat.sub_add_cancel (by omega : k.val ≤ d)]
    exact (show (d-k.val+i)%(d+1) = d by omega).trans (Nat.mod_eq_of_lt (by omega)).symm
  have t : i ≡ k.val [MOD d+1] := Nat.ModEq.add_left_cancel' _ w
  exact a (Fin.ext (Eq.trans t (Nat.mod_eq_of_lt k.isLt)))

theorem cut_at (u : Orbit f) (p : Period f d) (s i j : ℕ) :
    dot (f i) (f j) = dot (f ((s+i)%(d+1))) (f ((s+j)%(d+1))) := by
  rw [← p,← p,u.shift]

theorem missing (u : Orbit f) (v : Orbit g) (p : Period f d) (q : Period g d)
    (h : ¬ Window f g d) (a : Y → ℕ) (r : ¬ Function.Surjective (residue d ∘ a)) :
    RayFrame.Same (f ∘ a) (g ∘ a) := by
  obtain ⟨c,e⟩ := (phase_match u v).mp h
  rw [Function.Surjective] at r
  push_neg at r
  obtain ⟨b,t⟩ := r
  let l (i : Y) := (d-b.val+a i)%(d+1)
  have w (i : Y) : l i < d := move_gap (t i)
  refine RayFrame.align (c:=c ∘ l) ⟨fun i => e.1 _,?_⟩
  intro i j
  simp only [Function.comp_apply]
  rw [cut_at u p (d-b.val),cut_at v q (d-b.val)]
  exact e.2 _ (w i) _ (w j)

end ClockNetwork.FullPeriod
