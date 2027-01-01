import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/- Where the energy of a field is counted from. -/
namespace Zero
open Filter Topology

/-- The energy density that an observer with the speed v sees in something with
    the energy density ε, the pressure p and no flow of energy. -/
noncomputable def seen (ε p v : ℝ) : ℝ := (ε + v ^ 2 * p) / (1 - v ^ 2)

/-- **Empty space looks the same to moving observers** only if its pressure is
    minus its energy density. One moving observer is enough. -/
theorem same {ε p v : ℝ} (v0 : v ≠ 0) (v1 : v ^ 2 < 1) : seen ε p v = ε ↔ p = -ε := by
  have d : 1 - v ^ 2 ≠ 0 := by linarith
  have w : v ^ 2 ≠ 0 := pow_ne_zero 2 v0
  rw [seen, div_eq_iff d]
  constructor
  · intro h; exact mul_left_cancel₀ w (by linear_combination h)
  · rintro rfl; ring

/-- **Then only one number is free.** If the energy F(V) in the volume V changes
    by minus the pressure times the change of the volume, and the pressure is
    minus the energy density, then F(V) is a fixed number times V. -/
theorem volume {F : ℝ → ℝ} (h : ∀ V, 0 < V → HasDerivAt F (-(-(F V / V))) V) {V : ℝ} (hV : 0 < V) : F V = F 1 * V := by
  have d : ∀ V ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun V => F V / V) 0 V := fun V hV => by
    have V0 : V ≠ 0 := (Set.mem_Ioi.mp hV).ne'
    refine ((h V hV).div (hasDerivAt_id V) V0).congr_deriv ?_
    simp only [id]; field_simp; ring
  have c := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun V => F V / V) (fun V hV => (d V hV).differentiableAt.differentiableWithinAt)
    (fun V hV => by
      have := (d V hV).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hV)
      rw [this]; ext; simp) (Set.mem_Ioi.mpr hV) (Set.mem_Ioi.mpr one_pos)
  simp only [div_one] at c
  rw [← c]; field_simp

/-- The energy of a pair with the mass m and the momentum κ at the volume one.
    The two states have plus and minus this energy, counted from the middle. -/
noncomputable def pair (m κ V : ℝ) : ℝ := Real.sqrt (m ^ 2 + (κ * V ^ (-(1 / 3) : ℝ)) ^ 2)

/-- **Counting from the middle is not allowed for finitely many momenta.** The
    lowest energy would then be minus the sum of the `pair`s. If this is a fixed
    number times the volume, as empty space needs, there are no pairs, or they
    have neither mass nor momentum. -/
theorem middle {ι : Type*} (S : Finset ι) (m : ℝ) (κ : ι → ℝ) {ρ : ℝ} (h : ∀ V, 1 ≤ V → -∑ j ∈ S, pair m (κ j) V = ρ * V) :
    ρ = 0 ∧ ∀ j ∈ S, m = 0 ∧ κ j = 0 := by
  have n : ∀ V j, 0 ≤ pair m (κ j) V := fun V j => Real.sqrt_nonneg _
  have lim : ∀ j, Tendsto (fun V => pair m (κ j) V) atTop (𝓝 (Real.sqrt (m ^ 2 + (κ j * 0) ^ 2))) := fun j =>
    ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul (κ j)).pow 2).const_add _).sqrt
  have l1 := (tendsto_finset_sum S fun j _ => lim j).neg
  have ρ0 : ρ = 0 := by
    have l2 := l1.mul tendsto_inv_atTop_zero
    rw [mul_zero] at l2
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) l2
    filter_upwards [eventually_ge_atTop 1] with V hV
    have : V ≠ 0 := by linarith
    rw [h V hV]; field_simp
  refine ⟨ρ0, fun j hj => ?_⟩
  have z := h 1 le_rfl
  rw [ρ0, zero_mul, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun j _ => n 1 j] at z
  have := z j hj
  rw [pair, Real.one_rpow, mul_one, Real.sqrt_eq_zero (by positivity)] at this
  constructor <;> nlinarith [sq_nonneg m, sq_nonneg (κ j)]

/-- **For finitely many momenta the zero is fixed.** Let the lowest energy of
    the field stay bounded, as it does for finitely many momenta in every way of
    counting with a constant shift. If it is a fixed number times the volume, it
    is zero at every size. -/
theorem lowest {F : ℝ → ℝ} {ρ K : ℝ} (b : ∀ V, 1 ≤ V → |F V| ≤ K) (h : ∀ V, 1 ≤ V → F V = ρ * V) : ρ = 0 ∧ ∀ V, 1 ≤ V → F V = 0 := by
  have ρ0 : ρ = 0 := by
    by_contra n
    have a := abs_pos.mpr n
    have K0 : 0 ≤ K := (abs_nonneg _).trans (b 1 le_rfl)
    have V1 : 1 ≤ 1 + (K + 1) / |ρ| := by have : 0 ≤ (K + 1) / |ρ| := by positivity
                                          linarith
    have := b _ V1
    rw [h _ V1, abs_mul, abs_of_pos (by linarith : 0 < 1 + (K + 1) / |ρ|), mul_add, mul_div_cancel₀ _ a.ne'] at this
    linarith
  exact ⟨ρ0, fun V hV => by rw [h V hV, ρ0, zero_mul]⟩

#print axioms same
#print axioms volume
#print axioms middle
#print axioms lowest
end Zero
