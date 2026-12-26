import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/- Moves that keep a bounded region keep an inner product. -/
namespace Invariant
open MeasureTheory Matrix Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The region dual to B. -/
def dual (B : Set (ι → ℝ)) : Set (ι → ℝ) := {w | ∀ x ∈ B, |w ⬝ᵥ x| ≤ 1}

omit [DecidableEq ι] in
theorem dot_cont (x : ι → ℝ) : Continuous fun w : ι → ℝ => w ⬝ᵥ x := by
  unfold dotProduct; fun_prop

omit [DecidableEq ι] in
theorem dual_closed (B : Set (ι → ℝ)) : IsClosed (dual B) := by
  have : dual B = ⋂ x ∈ B, {w | |w ⬝ᵥ x| ≤ 1} := by ext w; simp [dual]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_le (dot_cont x).abs continuous_const

omit [DecidableEq ι] in
theorem dot_le (w x : ι → ℝ) : |w ⬝ᵥ x| ≤ Fintype.card ι * (‖w‖ * ‖x‖) := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ‖w‖ * ‖x‖) fun i _ => ?_).trans (by simp)
  rw [abs_mul]
  exact mul_le_mul (norm_le_pi_norm w i) (norm_le_pi_norm x i) (abs_nonneg _) (norm_nonneg _)

omit [DecidableEq ι] in
/-- The dual of a bounded region contains all small vectors. -/
theorem dual_near {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B) : ∃ ε > 0, Metric.ball 0 ε ⊆ dual B := by
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  let c : ℝ := Fintype.card ι
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨1 / (c * (|C| + 1) + 1), by positivity, fun w hw x hx => (dot_le w x).trans ?_⟩
  have hw : ‖w‖ < 1 / (c * (|C| + 1) + 1) := by simpa using hw
  have hx : ‖x‖ ≤ |C| + 1 := ((hC x hx).trans (le_abs_self C)).trans (by linarith)
  have p : 0 < c * (|C| + 1) + 1 := by positivity
  have h1 : ‖w‖ * (c * (|C| + 1) + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hw.le p.le
    rwa [one_div, inv_mul_cancel₀ p.ne'] at this
  calc c * (‖w‖ * ‖x‖) ≤ c * (‖w‖ * (|C| + 1)) := by gcongr
    _ ≤ ‖w‖ * (c * (|C| + 1) + 1) := by nlinarith [norm_nonneg w]
    _ ≤ 1 := h1

/-- The dual of a region with an interior is bounded. -/
theorem dual_bounded {B : Set (ι → ℝ)} (hB : (interior B).Nonempty) : Bornology.IsBounded (dual B) := by
  obtain ⟨p, hp⟩ := hB
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have sub : Metric.ball p r ⊆ B := hr.trans interior_subset
  refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 4 / r)).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 := hw p (sub (Metric.mem_ball_self r0))
  have h2 := hw (p + Pi.single i (r / 2)) (sub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith))
  rw [dotProduct_add, dotProduct_single] at h2
  have h3 : |w i * (r / 2)| ≤ 2 := by
    have := abs_sub (w ⬝ᵥ p + w i * (r / 2)) (w ⬝ᵥ p)
    rw [add_sub_cancel_left] at this
    linarith
  rw [abs_mul, abs_of_pos (show 0 < r / 2 by positivity)] at h3
  rw [Real.norm_eq_abs, le_div_iff₀ r0]
  linarith

/-- **Moves that keep a bounded region keep an inner product.** -/
theorem inner {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B) (hi : (interior B).Nonempty) :
    ∃ g : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ, (∀ x y, g x y = g y x) ∧ (∀ x, x ≠ 0 → 0 < g x x) ∧
      ∀ M : Matrix ι ι ℝ, M.det ≠ 0 → (∀ x, x ∈ B ↔ M *ᵥ x ∈ B) → ∀ x y, g (M *ᵥ x) (M *ᵥ y) = g x y := by
  have comp : IsCompact (dual B) := Metric.isCompact_of_isClosed_isBounded (dual_closed B) (dual_bounded hi)
  have meas : MeasurableSet (dual B) := (dual_closed B).measurableSet
  obtain ⟨ε, ε0, near⟩ := dual_near hB
  have int : ∀ x y : ι → ℝ, IntegrableOn (fun w : ι → ℝ => (w ⬝ᵥ x) * (w ⬝ᵥ y)) (dual B) := fun x y =>
    ((dot_cont x).mul (dot_cont y)).continuousOn.integrableOn_compact comp
  let g : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun x y => ∫ w in dual B, (w ⬝ᵥ x) * (w ⬝ᵥ y))
    (fun x x' y => by
      rw [← integral_add (int x y) (int x' y)]
      simp only [dotProduct_add, add_mul])
    (fun c x y => by
      rw [smul_eq_mul, ← integral_const_mul]
      simp only [dotProduct_smul, smul_eq_mul, mul_assoc])
    (fun x y y' => by
      rw [← integral_add (int x y) (int x y')]
      simp only [dotProduct_add, mul_add])
    (fun c x y => by
      rw [smul_eq_mul, ← integral_const_mul]
      simp only [dotProduct_smul, smul_eq_mul, mul_left_comm])
  have gdef : ∀ x y, g x y = ∫ w in dual B, (w ⬝ᵥ x) * (w ⬝ᵥ y) := fun _ _ => rfl
  refine ⟨g, fun x y => ?_, fun x hx => ?_, fun M hM keep x y => ?_⟩
  · rw [gdef, gdef]; simp only [mul_comm]
  · rw [gdef, setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun w => mul_self_nonneg _) (int x x)]
    have op : IsOpen (Function.support (fun w : ι → ℝ => (w ⬝ᵥ x) * (w ⬝ᵥ x)) ∩ Metric.ball 0 ε) :=
      (((dot_cont x).mul (dot_cont x)).isOpen_support).inter Metric.isOpen_ball
    refine (op.measure_pos volume ⟨(ε / (2 * ‖x‖)) • x, ?_, ?_⟩).trans_le
      (measure_mono (inter_subset_inter_right _ near))
    · have nx := norm_pos_iff.mpr hx
      have : x ⬝ᵥ x ≠ 0 := fun e => hx (dotProduct_self_eq_zero.mp e)
      rw [Function.mem_support, smul_dotProduct, smul_eq_mul]
      exact mul_self_ne_zero.mpr (mul_ne_zero (by positivity) this)
    · have nx := norm_pos_iff.mpr hx
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
      linarith
  · let Φ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' Mᵀ
    have hΦ : ∀ w x, Φ w ⬝ᵥ x = w ⬝ᵥ M *ᵥ x := fun w x => by
      show (Mᵀ *ᵥ w) ⬝ᵥ x = _
      rw [mulVec_transpose, dotProduct_mulVec]
    have dΦ : LinearMap.det Φ ≠ 0 := by rwa [LinearMap.det_toLin', det_transpose]
    have pre : Φ ⁻¹' dual B = dual B := by
      ext w
      constructor
      · intro h y hy
        have e : M *ᵥ (M⁻¹ *ᵥ y) = y := by
          rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), one_mulVec]
        have := h (M⁻¹ *ᵥ y) ((keep _).mpr (by rwa [e]))
        rwa [hΦ, e] at this
      · intro h y hy
        show |Φ w ⬝ᵥ y| ≤ 1
        rw [hΦ]; exact h _ ((keep y).mp hy)
    have one : ENNReal.ofReal |(LinearMap.det Φ)⁻¹| = 1 := by
      have := Measure.addHaar_preimage_linearMap (volume : Measure (ι → ℝ)) dΦ (dual B)
      rw [pre] at this
      have pos : volume (dual B) ≠ 0 := ((Metric.isOpen_ball.measure_pos volume
        ⟨0, Metric.mem_ball_self ε0⟩).trans_le (measure_mono near)).ne'
      exact ((ENNReal.mul_left_inj pos comp.measure_ne_top).mp (by rw [one_mul]; exact this)).symm
    have mp : Measure.map Φ (volume : Measure (ι → ℝ)) = volume := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ dΦ, one, one_smul]
    have contΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
    rw [gdef, gdef]
    conv_rhs => rw [← mp]
    rw [setIntegral_map meas ((dot_cont x).mul (dot_cont y)).aestronglyMeasurable contΦ.aemeasurable, pre]
    simp only [hΦ]

/-- Coordinates in which an inner product is the usual one, and a chosen
    vector lies along the first axis. -/
theorem axes {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
    (dim : Module.finrank ℝ V = m + 1) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ x y, g x y = g y x)
    (pos : ∀ x, x ≠ 0 → 0 < g x x) (u : V) (hu : u ≠ 0) :
    ∃ e : Module.Basis (Fin (m + 1)) ℝ V, (∀ i j, g (e i) (e j) = if i = j then 1 else 0) ∧
      ∃ r : ℝ, 0 < r ∧ u = r • e 0 := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => g x y
      conj_inner_symm := fun x y => symm y x
      re_inner_nonneg := fun x => by
        by_cases h : x = 0
        · subst h; simp
        · exact (pos x h).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x h => by
        by_contra ne; exact (pos x ne).ne' h }
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore core
  have nu := norm_pos_iff.mpr hu
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := V)
    (ι := Fin (m + 1)) (by rw [dim, Fintype.card_fin]) (v := fun _ => ‖u‖⁻¹ • u) (s := {0}) (by
      constructor
      · rintro ⟨i, hi⟩
        show ‖‖u‖⁻¹ • u‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nu.ne']
      · rintro ⟨i, hi⟩ ⟨j, hj⟩ ne
        exact absurd (Subtype.ext (hi.trans hj.symm)) ne)
  refine ⟨b.toBasis, fun i j => ?_, ‖u‖, nu, ?_⟩
  · have := orthonormal_iff_ite.mp b.orthonormal i j
    simpa using this
  · rw [OrthonormalBasis.coe_toBasis, hb 0 rfl, smul_smul, mul_inv_cancel₀ nu.ne', one_smul]

#print axioms dual_near
#print axioms dual_bounded
#print axioms inner
#print axioms axes
end Invariant
