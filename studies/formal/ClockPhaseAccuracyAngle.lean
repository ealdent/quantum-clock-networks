import Formal.ClockPhaseAccuracyBounds

/-!
Parameterize a binary law by the angle of its vector
of square roots. The affinity condition is exactly an
angular distance condition on the first quadrant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseAccuracy
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {u : Z → ℂ} {e : Z → ℂ} {α β γ x y : ℝ}
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


def tilt (x : ℝ) := arccos (√x)

theorem limits (x : ℝ) : tilt x ∈ Set.Icc 0 (π/2) :=
  ⟨arccos_nonneg _,arccos_le_pi_div_two.mpr (sqrt_nonneg _)⟩

theorem coords (h : x ∈ Set.Icc (0:ℝ) 1) :
    cos (tilt x) = √x ∧ sin (tilt x) = √(1-x) := by
  have u := sqrt_le_one.mpr h.2
  exact ⟨cos_arccos (by linarith [sqrt_nonneg x]) u,
    by rw [tilt,sin_arccos,sq_sqrt h.1]⟩

theorem angle (a : x ∈ Set.Icc (0:ℝ) 1) (b : y ∈ Set.Icc (0:ℝ) 1) :
    cos |tilt x-tilt y| = DualTone.affinity x y := by
  rw [cos_abs,cos_sub,(coords a).1,(coords b).1,(coords a).2,(coords b).2,DualTone.affinity]

theorem angular (a : x ∈ Set.Icc (0:ℝ) 1) (b : y ∈ Set.Icc (0:ℝ) 1)
    (k : δ ∈ Set.Icc 0 (π/2)) :
    Close δ x y ↔ |tilt x-tilt y| ≤ δ := by
  have p : δ ≤ π := by linarith [k.2,pi_pos]
  rw [show Close δ x y ↔ cos δ ≤ DualTone.affinity x y from
    ⟨fun h => h.overlap,fun h => ⟨a,b,k,h⟩⟩,← angle a b]
  refine ⟨fun t => ?_,cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) p⟩
  have q : |tilt x-tilt y| ≤ π := by
    rw [abs_le]
    constructor <;> linarith [(limits x).1,(limits y).1,(limits x).2,(limits y).2,pi_pos]
  simpa only [arccos_cos k.1 p,arccos_cos (abs_nonneg _) q] using arccos_le_arccos t

theorem read (h : x ∈ Set.Icc (0:ℝ) 1) :
    probability ToneRead.yes (ray (ToneRead.bit (2*tilt x))) = x := by
  rw [prob_ray,ToneRead.born,DualTone.chance,add_div,← cos_sq,(coords h).1,sq_sqrt h.1]

end ClockNetwork.PhaseAccuracy
