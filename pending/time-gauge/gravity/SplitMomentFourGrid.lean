import SplitMomentFourSum
import SplitMomentBase

/-! # Smearing the normalized ADM cells on the actual growing Fourier cubes -/
noncomputable section
namespace ADM.Split.Moment.Four
open SplitLimit SplitWick SplitADM TorusSpace
open Wave.Cube (Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential cell A

/-- The full ordered sum is bounded on every grid, with a constant
depending on the two fixed polynomial vectors and the lapse. -/
theorem smeared (u v : Grid.Poly Frequency Slot) (f : R)
    {C : ℝ} (hC : 0 < C)
    (hc : ∀ j, Controlled (n:=W.index j) (fun x y z w => Grid.gram u
      ((cell j x * cell j y * cell j z * cell j w) v)) C) :
    ∃ D : ℝ, 0 < D ∧ ∀ j,
      ‖Grid.gram u ((A f j * A f j * A f j * A f j) v)‖ ≤ D := by
  obtain ⟨M,hM,ha⟩ := sample_bound f
  refine ⟨(3 * 9^3 * 25^3 + 1) * (M^4 * C),by positivity,fun j => ?_⟩
  have hs (s : Site (W.index j)) : ‖(sample (W.index j) f s:ℂ)‖ ≤ M := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ha _ _
  let a (s : Site (W.index j)) := (sample (W.index j) f s:ℂ)
  let L := Cloud.test u v
  have h : Controlled (n:=W.index j)
      (fun x y z w => L (cell j x * cell j y * cell j z * cell j w)) C := hc j
  have he := fourth (n:=W.index j) L a (cell j) hC.le hs h
  dsimp only [L,a,normalized,weighted,Cloud.test_apply] at he
  unfold A
  exact he

#print axioms smeared
end ADM.Split.Moment.Four
