import GowdyOrbitPack

/-! # Strong implementation of square-summable pure momentum labels -/
noncomputable section
namespace ADM.Gowdy.OrbitLimit
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval Classical
open Real (exp)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

def kick (X Y : ℕ → ℝ) (r : ℝ) (i : ℕ) : Op H₂ :=
  W₂ (OrbitPack.label r (X i) (Y i))

theorem kick_vacuum (X Y : ℕ → ℝ) (r : ℝ) (i : ℕ) :
    ⟪Position₂.h.val, kick X Y r i Position₂.h.val⟫_ℂ =
      (exp (-(r^2 / 4 * (X i ^ 2 + Y i ^ 2))) : ℂ) := by
  change ⟪vacuum₂, W₂ (OrbitPack.label r (X i) (Y i)) vacuum₂⟫_ℂ = _
  rw [W₂_vacuum, ← coherent_origin, coherent_gram]
  simp only [origin, OrbitPack.label, Label.symp, Label.distanceSq, zero_mul, mul_zero,
    sub_zero, zero_add, neg_zero, zero_div, phase_zero, one_mul]
  congr 2
  ring

variable {X Y : ℕ → ℝ}

theorem restricted (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) :
    Product.Restricted Position₂.h (kick X Y r) := by
  refine Product.Restricted.of_overlap _ (kick_vacuum X Y r) (fun i => (Real.exp_pos _).le) ?_
  refine Summable.of_nonneg_of_le ?_ ?_ (hs.mul_left (r^2 / 4))
  · intro i
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))
  intro i
  linarith only [Real.add_one_le_exp (-(r^2 / 4 * (X i ^ 2 + Y i ^ 2)))]

/-- Outside the square-summable domain these total definitions return the vacuum. -/
def input (X Y : ℕ → ℝ) (r : ℝ) : Sector :=
  if hs : Summable (fun i => X i ^ 2 + Y i ^ 2) then
    implement Position₂.h (kick X Y r) (restricted hs r) vacuumKet
  else vacuumKet

def projection (X Y : ℕ → ℝ) (r : ℝ) : fixed :=
  fixed.orthogonalProjection (input X Y r)

def weight (X Y : ℕ → ℝ) (r : ℝ) : ℝ := ‖projection X Y r‖

def prepared (X Y : ℕ → ℝ) (r : ℝ) : fixed :=
  if weight X Y r = 0 then Physical.vacuum else (weight X Y r : ℂ)⁻¹ • projection X Y r

theorem input_unit (X Y : ℕ → ℝ) (r : ℝ) : ‖input X Y r‖ = 1 := by
  unfold input
  split_ifs
  · rw [LinearIsometryEquiv.norm_map, Physical.unit]
  exact Physical.unit

theorem prepared_unit (X Y : ℕ → ℝ) (r : ℝ) : ‖prepared X Y r‖ = 1 := by
  rw [prepared]
  split_ifs with h
  · exact vacuum_unit
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ weight X Y r from norm_nonneg _)]
  exact inv_mul_cancel₀ h

theorem cutoff_input (n : ℕ) (X Y : ℕ → ℝ) (r : ℝ) :
    cutoff Position₂.h (kick X Y r) n vacuumKet = OrbitPack.input (Finset.range n) X Y r := by
  rw [vacuumKet, cutoff_ket, OrbitPack.input, gen]
  apply congrArg ket
  apply Subtype.ext
  funext i
  rw [change_apply]
  by_cases hi : i ∈ Finset.range n
  · rw [if_pos hi]
    simp only [pack, OrbitPack.data, if_pos hi]
    exact W₂_vacuum _
  rw [if_neg hi]
  simp only [pack, OrbitPack.data, if_neg hi, coherent_origin]
  rfl

theorem input_tendsto (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) :
    Tendsto (fun n => OrbitPack.input (Finset.range n) X Y r) atTop (𝓝 (input X Y r)) := by
  rw [input, dif_pos hs]
  exact (implement_tendsto Position₂.h _ (restricted hs r) vacuumKet).congr
    (fun n => cutoff_input n X Y r)

theorem projection_tendsto (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) :
    Tendsto (fun n => OrbitPack.projection (Finset.range n) X Y r) atTop
      (𝓝 (projection X Y r)) := by
  simp only [OrbitPack.projection_eq]
  exact (fixed.orthogonalProjection.continuous.tendsto _).comp (input_tendsto hs r)

theorem weight_tendsto (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) :
    Tendsto (fun n => OrbitPack.weight (Finset.range n) X Y r) atTop (𝓝 (weight X Y r)) :=
  (projection_tendsto hs r).norm

#print axioms kick
#print axioms kick_vacuum
#print axioms restricted
#print axioms input
#print axioms projection
#print axioms weight
#print axioms prepared
#print axioms input_unit
#print axioms prepared_unit
#print axioms cutoff_input
#print axioms input_tendsto
#print axioms projection_tendsto
#print axioms weight_tendsto
end ADM.Gowdy.OrbitLimit
