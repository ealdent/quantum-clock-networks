import SliceWaveSharpCore

/-! # Matching the three-dimensional local-form lower bound at every launch time -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

variable {δ : ℝ}

theorem output_norm (r δ : ℝ) (x : X) (u : C) :
    ‖output r δ x u‖ = ‖output r δ 0 u‖ := by
  rw [← add_zero x,← output_move,LinearIsometry.norm_map]

theorem small (hd : δ ≤ 1/(6*π)) : δ ≤ 1 :=
  hd.trans ((div_le_one (by positivity : 0 < 6 * π)).mpr (by linarith [Real.two_le_pi]))

theorem product_lower (u : C) (r : ℝ) (hd : 0 < δ) (hs : δ ≤ 1/(6*π)) :
    (2/π * ‖u.val‖^2) / (2*(4*π*(3/2))^3) / δ^2 ≤
      ‖output r δ 0 u‖ * ‖output (r+δ) δ 0 u‖ := by
  have he : |(r+δ)-r| = δ := by rw [add_sub_cancel_left,abs_of_pos hd]
  have hh : 3/2 * |(r+δ)-r| ≤ 1/(4*π) := by
    rw [he]
    exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq (by ring)
  have ho := LocalForm.growth_exact (a:=fun t => signal t u)
    (w:=fun x => output r |(r+δ)-r| x u) (b:=output (r+δ) |(r+δ)-r| 0 u)
    (y:=0) fixed (output_move r _ u) (by norm_num : (0:ℝ) < 3/2)
    (show r ≠ r+δ by linarith) hh
    (cone u (he.symm ▸ hd) (he.symm ▸ small hs))
    (signal_projection (he.symm ▸ hd) (he.symm ▸ small hs) _ _ _)
    (signal_projection (he.symm ▸ hd) (he.symm ▸ small hs) _ _ _)
    (signal_floor (he.symm ▸ small hs) u)
  rwa [he] at ho

/-- Both constants can be fixed for the entire orbit and all observation points. -/
theorem sharp_on_core (u : C) (hu : u ≠ 0) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/(6*π) →
      ∀ r x, lo/δ ≤ ‖output r δ x u‖ ∧ ‖output r δ x u‖ ≤ hi/δ := by
  obtain ⟨K,hK⟩ := every_budget u
  let A := (2/π * ‖u.val‖^2) / (2*(4*π*(3/2))^3)
  let B := 1 + |K|
  have hn : 0 < ‖u.val‖ := norm_pos_iff.mpr (fun h => hu (Subtype.ext h))
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hk : K ≤ B := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨A/B,B,div_pos ha hb,hb,?_⟩
  intro δ hd hs r x
  have hsup (s : ℝ) := (hK δ hd (small hs) s 0).trans (div_le_div_of_nonneg_right hk hd.le)
  rw [output_norm]
  refine ⟨?_,hsup r⟩
  have hp : A / δ^2 ≤ ‖output r δ 0 u‖ * (B/δ) :=
    (product_lower u r hd hs).trans
      (mul_le_mul_of_nonneg_left (hsup _) (norm_nonneg _))
  field_simp at hp ⊢
  nlinarith only [hp]

def floorCost : ℝ := Real.sqrt ((2/π)/(2*(4*π*(3/2))^3))

theorem floorCost_pos : 0 < floorCost := by unfold floorCost; positivity

/-- The same vacuum for every resolution δ and every time. -/
theorem sharp_vacuum (hd : 0 < δ) (hs : δ ≤ 1/(6*π)) (r : ℝ) (x : X) :
    floorCost / δ ≤ ‖output r δ x ground‖ ∧ ‖output r δ x ground‖ ≤ bound / δ := by
  refine ⟨?_,wave_budget hd (small hs) _ _⟩
  have hu := small hs
  have he (t : ℝ) : ‖output t δ 0 ground‖ = ‖output r δ x ground‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (wave_sq hd hu t 0).trans (wave_sq hd hu r x).symm
  have hh := product_lower ground r hd hs
  rw [he r,he (r+δ),ground_unit,one_pow,mul_one,← sq] at hh
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [floorCost,div_pow,Real.sq_sqrt (by positivity)]
  exact hh

#print axioms sharp_on_core
#print axioms sharp_vacuum
end Particles
end ADM.Slice.WaveSharp
