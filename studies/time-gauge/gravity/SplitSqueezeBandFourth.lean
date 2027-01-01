import SplitSqueezeBandSize
import SplitSqueezeBandWick
import SplitLocalFour

/-! # A fourth moment bound uniform in both Gaussian widths and in the cutoff -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}

def unitBlock (j : ℕ) (d r : ℝ) (x : Stage j) : Piece j :=
  (block j d r x).scale (size (W.index j) d r * Real.sqrt (count (W.index j)))⁻¹

theorem unit_mass : ∃ B : ℝ, 0 < B ∧ ∀ (j : ℕ) (d r : ℝ), d ≠ 0 →
    ∀ x : Stage j, mass (unitBlock j d r x) ≤ B := by
  obtain ⟨B,hB,H⟩ := block_mass
  refine ⟨B,hB,?_⟩
  intro j d r hd x
  have hp := mul_pos (size_pos (W.index j) hd r) (Real.sqrt_pos.mpr (count_pos (W.index j)))
  rw [unitBlock,mass_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm _ B]
  exact H j d r x

def rescaled (j : ℕ) (d r : ℝ) : Repeat.End :=
  (size (W.index j) d r : ℂ)⁻¹ • (grid (W.index j) (normal 1)).wick (system _ d r)

theorem rescaled_eq (j : ℕ) (d r : ℝ) :
    rescaled j d r =
      Moment.Four.normalized (fun _ => 1) (fun x => (unitBlock j d r x).wick (Cloud.S j Slot)) := by
  rw [rescaled,rebuild]
  simp only [Moment.Four.normalized,Moment.Four.weighted,one_mul,unitBlock,Block.wick_scale,
    ← Finset.smul_sum,smul_smul,Complex.ofReal_inv,Complex.ofReal_mul]
  congr 1
  rw [←mul_inv,←mul_inv, mul_left_comm,←sq,←Complex.ofReal_pow,
    Real.sq_sqrt (count_pos _).le]

theorem fourth : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (d r : ℝ), d ≠ 0 →
    let A := rescaled j d r
    ‖Grid.gram 1 ((A * A * A * A) 1)‖ ≤ C := by
  obtain ⟨B,hB,H⟩ := unit_mass
  obtain ⟨C,hC,h⟩ := LocalFour.fourth_bound hB
  refine ⟨C,hC,?_⟩
  intro j d r hd
  rw [rescaled_eq]
  exact h j _ (H j d r hd) (fun x => Block.On.scale _ (block_length j d r x))
    (fun x => Block.On.scale _ (block_local j d r x))

#print axioms unit_mass
#print axioms rescaled_eq
#print axioms fourth

end ADM.Split.Squeeze.Band
