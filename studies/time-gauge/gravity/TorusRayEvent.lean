import TorusRayProject

/-! # Error of an invariant observable from a spectral event in the symbol -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
variable {S : Finset Site}

def miss (ε L : ℝ) {α : Type} (f : α → ℝ) (y : α) : ℝ := if ε ≤ |f y-L| then 1 else 0

theorem miss_measurable (ε L : ℝ) {α : Type} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (miss ε L f) :=
  Measurable.ite (measurableSet_le measurable_const (hf.sub_const L).abs)
    measurable_const measurable_const

theorem miss_bound (ε L : ℝ) {α : Type} (f : α → ℝ) (y : α) : |miss ε L f y| ≤ 1 := by
  unfold miss
  split <;> norm_num

theorem miss_nonneg (ε L : ℝ) {α : Type} (f : α → ℝ) (y : α) : 0 ≤ miss ε L f y := by
  unfold miss
  split <;> norm_num

theorem invariant_miss (ε L : ℝ) (f : (AllMode → ℂ) → ℝ)
    (hi : ∀ j : I, Invariant (component j) f) (j : I) :
    Invariant (component j) (miss ε L f) := by
  intro t z
  rw [miss,miss,hi j]

variable (f : (AllMode → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
  (hi : ∀ j : I, Invariant (component j) f)

/-- The event tests f, hence respects the constraint even when a norm ball
    around one coherent label would not be invariant. -/
theorem deviation (L ε : ℝ) (x : ↥neutral) (hx : ‖x‖ = 1) :
    ‖physical f hf hC hi x - (L : ℂ) • x‖^2 ≤
      ε^2 + (C+|L|)^2 * (⟪x.val,operator (miss ε L f) (miss_measurable ε L hf)
        (miss_bound ε L f) x.val⟫_ℂ).re := by
  let d := fun z => f z - L
  have hd : Measurable d := hf.sub_const _
  have hD (z) : |d z| ≤ C + |L| := (abs_sub _ _).trans (add_le_add_right (hC z) _)
  have hs (z) : |(|d z|^2)| ≤ (C+|L|)^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD z) _
  let ρ := fun z => ‖analyze AllMode x.val z‖^2
  have hρ : Integrable ρ (law AllMode) := by
    simpa only [one_mul] using diagonal_integrable (fun _ => (1:ℝ)) measurable_const
      (C:=1) (fun _ => by simp) x.val
  have hm : Integrable (fun z => miss ε L f z * ρ z) (law AllMode) :=
    diagonal_integrable _ (miss_measurable ε L hf) (miss_bound ε L f) x.val
  change ‖operator f hf hC x.val - (L:ℂ) • x.val‖^2 ≤ _
  rw [← operator_const L x.val,← ContinuousLinearMap.sub_apply,
    operator_sub f hf hC _ _ _ hD,diagonal,Complex.ofReal_re]
  refine le_trans (operator_square _ hd hD x.val) ?_
  have he : (∫ z, ρ z ∂law AllMode) = 1 := by
    unfold ρ
    rw [resolution_sq,Submodule.norm_coe,hx,one_pow]
  have hc := diagonal_integrable (fun z => |d z|^2) (hd.abs.pow_const 2) hs x.val
  calc
    _ ≤ ∫ z, ε^2 * ρ z + (C+|L|)^2 * (miss ε L f z * ρ z) ∂law AllMode := by
      apply integral_mono hc ((hρ.const_mul _).add (hm.const_mul _))
      intro z
      change |d z|^2 * ρ z ≤ ε^2 * ρ z + (C + |L|)^2 * (miss ε L f z * ρ z)
      rw [← mul_assoc,← add_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      unfold miss
      split
      · rw [mul_one]
        exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) (hD z) _)
      · rename_i h
        rw [mul_zero,add_zero]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge h) _
    _ = _ := by
      rw [integral_add (hρ.const_mul _) (hm.const_mul _),integral_const_mul,integral_const_mul,
        he,mul_one]

#print axioms invariant_miss
#print axioms deviation
end ADM.Quantum.AntiWick.Infinite.Ray
