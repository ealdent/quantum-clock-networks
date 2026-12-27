import Formal.ClockLastFormRoot

/-!
At maximal delay, the first return modulus and the oriented endpoint triangle classify the entire step and starting vector up to one basis and one global step phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

variable {g' : ℕ → Y → ℂ} {a' b' : ℝ} {w' : ℂ}

theorem injective_phase (n : ℕ) (p : 0 < LastSignal.radius (n+2) a)
    (e : LastSignal.axis a + (LastSignal.radius (n+2) a : ℂ) *
        ((-1:ℂ)^n * conj (z^(n+1))) =
      LastSignal.axis a + (LastSignal.radius (n+2) a : ℂ) *
        ((-1:ℂ)^n * conj (q^(n+1)))) : z^(n+1) = q^(n+1) := by
  have r : (LastSignal.radius (n+2) a:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [add_right_inj,mul_right_inj' r,mul_right_inj' (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))] at e
  exact (starRingEnd ℂ).injective e

theorem same_coordinates (c : Coordinates f n w a b z) (r : Coordinates g' n w' a' b' q)
    (p : (triangle f (n+1) (n+1)).im ≠ 0)
    (e : ‖lag f (n+1)‖ = ‖lag g' (n+1)‖)
    (k : triangle f (n+1) (n+1) = triangle g' (n+1) (n+1)) :
    ∃ u, Coordinates g' n u a b z := by
  obtain ⟨l,m,j⟩ := interior c p
  have y : a' = a := r.first.trans (e.symm.trans c.first.symm)
  subst a'
  have t : b' = b := by nlinarith [r.law.leak,r.law.norm,c.law.norm]
  subst b'
  rw [c.triangles,r.triangles,LastSignal.splitter n c.law.norm,LastSignal.splitter n r.law.norm] at k
  exact select r l m c.law.unit (injective_phase n j k)

theorem identify (h : BasisChange U) (e : dot x x = 1) (u : BasisChange V) (l : dot v v = 1)
    (p : Fintype.card X = n+2) (r : Fintype.card Y = n+2)
    (d : Witness (SignWindow.run U x) (n+1)) (g : Gap (SignWindow.run V v) (n+1)) :
    Equivalent U x V v ↔ data U x (n+1) = data V v (n+1) := by
  refine ⟨fun a => a.invariant _,fun b => ?_⟩
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model (SignWindow.clock h e) p.le d.1
  obtain ⟨_,_,_,_,k⟩ := LastWindow.model (SignWindow.clock u l) r.le g
  obtain ⟨_,j⟩ := same_coordinates c k d.2 (congrArg Prod.fst b) (congrArg Prod.snd b)
  have i := (interior c d.2).2.1
  exact Equivalent.trans (Equivalent.flip ⟨_,_,canonical p c i⟩) ⟨_,_,canonical r j i⟩

end ClockNetwork.LastForm
