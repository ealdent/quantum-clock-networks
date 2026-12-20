import Formal.ClockSliceReadColumns

/-!
A continuum of possible origins leads to a finite family of tests, one for each value of the drift energy.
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


def clip (W : Z → ℝ) (z : ℝ) (v : Z → ℂ) : Z → ℂ :=
  fun i => if W i = z then v i else 0

theorem split (W : Z → ℝ) (v : Z → ℂ) (t : ℝ) :
    v * ExchangeRead.phase W t =
      ∑ z ∈ PhaseDrift.bins W, spin (z*t) • clip W z v := by
  funext i
  rw [PhaseDrift.bins,Finset.sum_apply,sum_eq_single_of_mem (W i) (mem_image_of_mem W (mem_univ _))]
  · simp [clip,ExchangeRead.phase,mul_comm]
  intro z _ b
  simp [clip,Ne.symm b]

theorem bins (h : State ρ) (p : UnitPhases D) (g : Effect T) :
    Silent T W ρ D ↔ ∀ z v, T (clip W z (D * op ρ v)) = 0 := by
  rw [silent h p g]
  constructor
  · intro b z v
    have a : ∀ k : Fin (PhaseDrift.bins W).card,
        T (fun i => spin (W i * PhaseDrift.sample (ExchangeRead.setting W) k) *
          (D * op ρ v) i) = 0 := by
      intro k
      convert b (PhaseDrift.sample (ExchangeRead.setting W) k) v using 2
      funext i
      simp only [Batch.start,Pi.mul_apply,ExchangeRead.phase]
      ring
    simpa [clip] using PhaseDrift.sweep (ExchangeRead.short W) a
      (fun y => if y = z then 1 else 0)
  intro b t v
  rw [Batch.start,mul_right_comm,split,map_sum]
  exact sum_eq_zero fun z _ => by rw [map_smul,b,smul_zero]

end ClockNetwork.SliceRead
