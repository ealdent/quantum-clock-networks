import Formal.ClockSliceReadSeparate

/-!
The conclusive click commutes with the drift and every diagonal conservation law respected by the initial state. Its probability is constant in the unknown origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SliceRead
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G W : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
variable {D E : Z → ℂ} {x y : Z} {z : ℝ}
variable {L : Form Z}


def Legal (W : Z → ℝ) (ρ : Mat Z) (T : Operator Z) :=
  Commute (Epoch.law W) (mat T) ∧
    ∀ H, ExchangeRead.Stationary H ρ → Commute (Epoch.law H) (mat T)

theorem commute (h : Fits L S) (g : Flat H S) :
    Commute (Epoch.law H) (mat (click L)) := by
  show _ * _ = _ * _
  ext x y : 1
  rw [Epoch.law,Matrix.diagonal_mul,Matrix.mul_diagonal,OrbitRead.entry]
  by_cases a : x ∈ S
  · by_cases b : y ∈ S
    · rw [g x a y b,mul_comm]
    rw [h y b,mul_zero,zero_mul,zero_mul,mul_zero]
  rw [h x a,map_zero,mul_zero,zero_mul,mul_zero]

theorem legal (h : Fits L S) (c : Circuit ρ S) (b : Flat W S) :
    Legal W ρ (click L) :=
  ⟨commute h b,fun _ g => commute h (stationary c g)⟩

theorem constant (a : Commute (Epoch.law W) (mat T)) (ρ : Mat Z) (D : Z → ℂ) (t : ℝ) :
    chance T W ρ D t = probability T (rotate D ρ) := by
  have b (s : ℝ) : chance T W ρ D s =
      probability T (Epoch.pinch W (rotate D ρ)) := by
    rw [chance,← Epoch.held a _ s,ExchangeRead.shifted]
    congr 1
    ext i j
    simp only [rotate,Batch.start,Pi.mul_apply,map_mul]
    ring
  have e : Batch.start W 0 D = D := by
    funext i
    simp [Batch.start,ExchangeRead.phase,spin,rotation]
  rw [b,← b 0,chance,e]

theorem detect (h : State ρ) (p : UnitPhases D) (q : UnitPhases E)
    (m : Conflict W ρ (E / D)) :
    ∃ L : Form Z, Legal W ρ (click L) ∧ Silent (click L) W ρ D ∧
      ∀ t, 0 < chance (click L) W ρ E t := by
  obtain ⟨S,c,b,r⟩ := m
  obtain ⟨L,g,z,v,e⟩ := build c r p
  have a := legal g c b
  refine ⟨L,a,fun t => ?_,fun t => lt_of_le_of_ne (bounds h q (effect L) t) ?_⟩
  · rw [constant a.1,kills h p (effect L)]
    exact fun w => (OrbitRead.kernel L _).mpr (z w)
  rw [ne_comm,constant a.1]
  exact fun u => e ((OrbitRead.kernel L _).mp ((kills h q (effect L)).mp u v))

end ClockNetwork.SliceRead
