import GowdyVolumeRotorSwap
import GowdyVolumeRotorLower

/-! # Matching growth of the physical interaction fluctuation

For bounded coordinate extents and fixed time the upper bound is
proportional to N times the square root of N. The lower bound has
the same order when the second coordinate extent is bounded below.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History VolumeGraph VolumeProp Real
open scoped InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

def upper (N m : ℕ) (δ η b : ℝ) := sqrt (3/2) * N * sqrt N * envelope m δ η b

theorem upper_nonneg (N m : ℕ) (δ η b : ℝ) : 0 ≤ upper N m δ η b := by
  unfold upper
  have := envelope_nonneg m δ η b
  positivity

theorem uniform_sq (ι : Type) [Fintype ι] :
    ‖uniform ι‖^2 = (Fintype.card ι : ℝ) := by
  simp [EuclideanSpace.norm_sq_eq,uniform_apply]

variable {N m : ℕ} [NeZero N] [NeZero m]
variable {δ η b : ℝ}

def centerValue (N m : ℕ) [NeZero N] [NeZero m] (δ η b : ℝ) :=
  average (potential (N := N) (m := m) δ η b)

theorem LinkState.noise_upper {X : Space N m}
    (hX : LinkState δ η b (centerValue N m δ η b) X) :
    ‖X‖ ≤ upper N m δ η b * ‖uniform (Config N m)‖ := by
  have he : ‖X‖^2 = ∑ c : Config N m, (potential δ η b c - centerValue N m δ η b)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun c _ => by
      rw [hX,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hu := upper_nonneg N m δ η b
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,mul_pow,uniform_sq]
  have hv := potential_variance (N := N) (m := m) δ η b
  simp only [Copies,Fintype.card_prod,Nat.cast_mul] at hv
  have hc := Fintype.card_pos (α := Config N m)
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * (Fintype.card (Config N m) : ℝ) by positivity)).mp
  refine hv.trans_eq ?_
  rw [upper,mul_pow,mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),
    sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem ready_center (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar b : ℝ) :
    ‖(regulator N m δ η hbar).C b (ready N m δ η hbar) - (centerValue N m δ η b : ℂ) • (ready N m δ η hbar)‖ ≤ upper N m δ η b := by
  let z := (centerValue N m δ η b : ℂ)
  have hn := (flat_link (N := N) (m := m) (δ := δ) η hbar b z).noise_upper
  change ‖(regulator N m δ η hbar).C b (flat N m δ η hbar) - z • (flat N m δ η hbar)‖ ≤ upper N m δ η b * ‖flat N m δ η hbar‖ at hn
  change ‖(regulator N m δ η hbar).C b (ready N m δ η hbar) - z • (ready N m δ η hbar)‖ ≤ _
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (flat_ne (N := N) (m := m) δ η hbar))).mp
  have hc : ‖(‖flat N m δ η hbar‖ : ℂ)‖ = ‖flat N m δ η hbar‖ := by simp
  rw [mul_comm ‖(regulator N m δ η hbar).C b (ready N m δ η hbar) - z • (ready N m δ η hbar)‖,← hc,← norm_smul,smul_sub,← map_smul,
    smul_comm _ z,ready,unitVector_smul,hc]
  exact hn

theorem ready_upper (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar b : ℝ) :
    spread (regulator N m δ η hbar) b (ready N m δ η hbar) ≤ upper N m δ η b := by
  have h := project_best (ready N m δ η hbar) ((regulator N m δ η hbar).C b (ready N m δ η hbar)) (centerValue N m δ η b : ℂ)
  rw [project_eq] at h
  exact h.trans (ready_center N m δ η hbar b)

theorem ready_sharp (hN : 3 ≤ N) (hδ : 0 ≤ δ) (η hbar b : ℝ) :
    spread (regulator N m δ η hbar) b (ready N m δ η hbar) ∈ Set.Icc (noise N m η) (upper N m δ η b) :=
  ⟨ready_spread η hbar b hN hδ,ready_upper N m δ η hbar b⟩


#print axioms upper
#print axioms upper_nonneg
#print axioms uniform_sq
#print axioms centerValue
#print axioms LinkState.noise_upper
#print axioms ready_center
#print axioms ready_upper
#print axioms ready_sharp
end ADM.Gowdy.VolumeRotor
