import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/- **When do the chances of several answers add?**

A state `Ψ` is asked with finitely many waves `g j`. What it says is `said (g j) Ψ`, the sum of `conj (g j) Ψ`. The part of the state that answers `w` account for is the square of the state less the square of what is left if `∑ g j • w j` is taken away (`part`). The largest such part is `most`. For one question alone it is exactly `‖said (g j) Ψ‖² / ν j`, where `ν j` is the sum of `‖g j‖²` (`most_one`).

**What is proved.** Let two different waves have at most the part `s` in common (`Exclude`), and let `(|F| - 1) s ≤ σ < 1`.
1. `part_le`: no answers account for more than `1 / (1 - σ)` times the sum of the single parts.
2. `le_part`: the answers that the state gives account for at least `1 - σ` times this sum.
3. `most_add`: so the largest part for all questions together is the sum of the single parts, up to `σ`.
4. `sum_le_whole`: the single parts together are at most the whole state, up to `σ`.
5. `after`: after the answer yes to one question, this question gets the same answer again, and each other one gets an answer of at most `s` times its length.

The waves need not have the same sum `ν j`. Nothing is asked of the state except that it is continuous on the bounded set `B`.

**What this does not show.** That the waves have little in common is a hypothesis here. `Separatepackets` proves it for packets. The whole is the sum of `‖Ψ‖²` over the heavy variables in `B`, which is not a probability that stays the same in time. -/
namespace Separateanswers
open scoped InnerProductSpace
open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {α : Type*}

/-! ### Sums over finitely many answers -/

/-- In a sum over all pairs of different things, each thing counts at most as often as there are others. -/
theorem pairs [DecidableEq α] (F : Finset α) (y : α → ℝ) : ∑ i ∈ F, ∑ j ∈ F.erase i, y i * y j ≤ ((F.card : ℝ) - 1) * ∑ i ∈ F, y i ^ 2 := by
  have a : ∑ i ∈ F, ∑ j ∈ F.erase i, y i * y j = (∑ i ∈ F, y i) ^ 2 - ∑ i ∈ F, y i ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.add_sum_erase F _ hi]
    ring
  have b := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) y
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at b
  rw [a]
  linarith

/-- What the answers `w` take away from the state, if `x` is what the state says and `O` what the questions have in common. -/
noncomputable def taken (F : Finset α) (O : α → α → ℂ) (x w : α → W) : ℝ := 2 * ∑ j ∈ F, (⟪w j, x j⟫_ℂ).re - ∑ i ∈ F, ∑ j ∈ F, (O i j * ⟪w i, w j⟫_ℂ).re

variable {F : Finset α} {O : α → α → ℂ} {ν : α → ℝ} {s σ : ℝ}

/-- The answers together have nearly the sum of their squares. -/
theorem nearly (self : ∀ i ∈ F, O i i = ν i) (ν0 : ∀ i ∈ F, 0 < ν i) (s0 : 0 ≤ s) (few : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ‖O i j‖ ≤ s * (√(ν i) * √(ν j))) (hσ : ((F.card : ℝ) - 1) * s ≤ σ) (w : α → W) :
    |∑ i ∈ F, ∑ j ∈ F, (O i j * ⟪w i, w j⟫_ℂ).re - ∑ i ∈ F, ν i * ‖w i‖ ^ 2| ≤ σ * ∑ i ∈ F, ν i * ‖w i‖ ^ 2 := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : α → ℝ, y = fun i => √(ν i) * ‖w i‖ := ⟨_, rfl⟩
  have y2 : ∀ i ∈ F, y i ^ 2 = ν i * ‖w i‖ ^ 2 := fun i hi => by rw [hy]; simp only; rw [mul_pow, Real.sq_sqrt (ν0 i hi).le]
  have e : ∑ i ∈ F, ∑ j ∈ F, (O i j * ⟪w i, w j⟫_ℂ).re - ∑ i ∈ F, ν i * ‖w i‖ ^ 2 = ∑ i ∈ F, ∑ j ∈ F.erase i, (O i j * ⟪w i, w j⟫_ℂ).re := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.add_sum_erase F _ hi, self i hi, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    have : (((‖w i‖ : ℝ) : ℂ) ^ 2).re = ‖w i‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    erw [this]
    ring
  rw [e]
  calc _ ≤ ∑ i ∈ F, ∑ j ∈ F.erase i, s * (y i * y j) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_))
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul]
        have h := mul_le_mul (few i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) (norm_inner_le_norm (𝕜 := ℂ) (w i) (w j)) (norm_nonneg _) (by positivity)
        refine h.trans_eq ?_
        rw [hy]; ring
    _ = s * ∑ i ∈ F, ∑ j ∈ F.erase i, y i * y j := by simp only [Finset.mul_sum]
    _ ≤ s * (((F.card : ℝ) - 1) * ∑ i ∈ F, y i ^ 2) := mul_le_mul_of_nonneg_left (pairs F y) s0
    _ = ((F.card : ℝ) - 1) * s * ∑ i ∈ F, y i ^ 2 := by ring
    _ ≤ σ * ∑ i ∈ F, y i ^ 2 := mul_le_mul_of_nonneg_right hσ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [Finset.sum_congr rfl y2]

/-- No choice of answers takes away more than the sum of the single parts, up to `σ`. -/
theorem taken_le (self : ∀ i ∈ F, O i i = ν i) (ν0 : ∀ i ∈ F, 0 < ν i) (s0 : 0 ≤ s) (few : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ‖O i j‖ ≤ s * (√(ν i) * √(ν j))) (hσ : ((F.card : ℝ) - 1) * s ≤ σ) (σ1 : σ < 1) (x w : α → W) :
    taken F O x w ≤ 1 / (1 - σ) * ∑ j ∈ F, ‖x j‖ ^ 2 / ν j := by
  have h := (abs_le.mp (nearly self ν0 s0 few hσ w)).1
  have t : 0 < 1 - σ := by linarith
  have p : 2 * ∑ j ∈ F, (⟪w j, x j⟫_ℂ).re - (1 - σ) * ∑ i ∈ F, ν i * ‖w i‖ ^ 2 ≤ 1 / (1 - σ) * ∑ j ∈ F, ‖x j‖ ^ 2 / ν j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have n := ν0 j hj
    have a : (⟪w j, x j⟫_ℂ).re ≤ ‖w j‖ * ‖x j‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have b : 1 / (1 - σ) * (‖x j‖ ^ 2 / ν j) + (1 - σ) * (ν j * ‖w j‖ ^ 2) - 2 * (‖w j‖ * ‖x j‖) = (‖x j‖ - (1 - σ) * ν j * ‖w j‖) ^ 2 / ((1 - σ) * ν j) := by field_simp; ring
    have c : 0 ≤ (‖x j‖ - (1 - σ) * ν j * ‖w j‖) ^ 2 / ((1 - σ) * ν j) := by positivity
    linarith
  rw [taken]
  linarith

/-- The answers that the state itself gives take away at least the sum of the single parts, up to `σ`. -/
theorem le_taken (self : ∀ i ∈ F, O i i = ν i) (ν0 : ∀ i ∈ F, 0 < ν i) (s0 : 0 ≤ s) (few : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ‖O i j‖ ≤ s * (√(ν i) * √(ν j))) (hσ : ((F.card : ℝ) - 1) * s ≤ σ) (x : α → W) :
    (1 - σ) * ∑ j ∈ F, ‖x j‖ ^ 2 / ν j ≤ taken F O x fun j => (((ν j)⁻¹ : ℝ) : ℂ) • x j := by
  have h := (abs_le.mp (nearly self ν0 s0 few hσ fun j => (((ν j)⁻¹ : ℝ) : ℂ) • x j)).2
  have a : ∑ i ∈ F, ν i * ‖(((ν i)⁻¹ : ℝ) : ℂ) • x i‖ ^ 2 = ∑ j ∈ F, ‖x j‖ ^ 2 / ν j := Finset.sum_congr rfl fun j hj => by
    have n := ν0 j hj
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
  have b : ∑ j ∈ F, (⟪(((ν j)⁻¹ : ℝ) : ℂ) • x j, x j⟫_ℂ).re = ∑ j ∈ F, ‖x j‖ ^ 2 / ν j := Finset.sum_congr rfl fun j hj => by
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    have : (((‖x j‖ : ℝ) : ℂ) ^ 2).re = ‖x j‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    erw [this]
    rw [div_eq_inv_mul]
  rw [a] at h
  rw [taken, b]
  linarith

/-! ### Questions to a state -/

/-- What the state says if one asks with `g`. -/
noncomputable def said (g : (ι → ℝ) → ℂ) (Ψ : (ι → ℝ) → W) : W := ∫ q, (starRingEnd ℂ) (g q) • Ψ q

/-- **Questions that nearly exclude each other.** The waves `g j` for `j` in `F` are zero outside `B`, the square of `g j` adds up to `ν j`, and two different ones have at most the part `s` in common. -/
structure Exclude (B : Set (ι → ℝ)) (F : Finset α) (g : α → (ι → ℝ) → ℂ) (ν : α → ℝ) (s : ℝ) : Prop where
  cont : ∀ i ∈ F, Continuous (g i)
  out : ∀ i ∈ F, ∀ q ∉ B, g i q = 0
  full : ∀ i ∈ F, ∫ q, ‖g i q‖ ^ 2 = ν i
  pos : ∀ i ∈ F, 0 < ν i
  few : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ‖∫ q, (starRingEnd ℂ) (g i q) * g j q‖ ≤ s * (√(ν i) * √(ν j))

/-- **The part of the state in `B` that the answers `w` account for**: the square of the state less the square of what is left without them. -/
noncomputable def part (B : Set (ι → ℝ)) (F : Finset α) (g : α → (ι → ℝ) → ℂ) (Ψ : (ι → ℝ) → W) (w : α → W) : ℝ := (∫ q in B, ‖Ψ q‖ ^ 2) - ∫ q in B, ‖Ψ q - ∑ j ∈ F, g j q • w j‖ ^ 2

/-- **The largest part** that answers to the questions in `F` can account for together. -/
noncomputable def most (B : Set (ι → ℝ)) (F : Finset α) (g : α → (ι → ℝ) → ℂ) (Ψ : (ι → ℝ) → W) : ℝ := ⨆ w : α → W, part B F g Ψ w

/-- The squares at one point. -/
theorem point (F : Finset α) (c : α → ℂ) (w : α → W) (v : W) :
    ‖v‖ ^ 2 - ‖v - ∑ j ∈ F, c j • w j‖ ^ 2 = 2 * ∑ j ∈ F, (⟪w j, (starRingEnd ℂ) (c j) • v⟫_ℂ).re - ∑ i ∈ F, ∑ j ∈ F, ((starRingEnd ℂ) (c i) * c j * ⟪w i, w j⟫_ℂ).re := by
  have a := norm_sub_sq (𝕜 := ℂ) v (∑ j ∈ F, c j • w j)
  have b : RCLike.re ⟪v, ∑ j ∈ F, c j • w j⟫_ℂ = ∑ j ∈ F, (⟪w j, (starRingEnd ℂ) (c j) • v⟫_ℂ).re := by
    rw [inner_re_symm, sum_inner, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, inner_smul_right]; rfl
  have d : ‖∑ j ∈ F, c j • w j‖ ^ 2 = ∑ i ∈ F, ∑ j ∈ F, ((starRingEnd ℂ) (c i) * c j * ⟪w i, w j⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, inner_smul_right, ← mul_assoc]; rfl
  rw [a, b, d]
  ring

section
variable [CompleteSpace W] {B : Set (ι → ℝ)} {g : α → (ι → ℝ) → ℂ} {Ψ : (ι → ℝ) → W}

/-- The part as a sum over the answers. -/
theorem part_taken (Bc : IsCompact B) (e : Exclude B F g ν s) (cΨ : ContinuousOn Ψ B) (w : α → W) :
    part B F g Ψ w = taken F (fun i j => ∫ q, (starRingEnd ℂ) (g i q) * g j q) (fun j => said (g j) Ψ) w := by
  have cc := Complex.continuous_conj
  have i₁ : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B := (cΨ.norm.pow 2).integrableOn_compact Bc
  have i₂ : IntegrableOn (fun q => ‖Ψ q - ∑ j ∈ F, g j q • w j‖ ^ 2) B :=
    ((cΨ.sub (continuousOn_finset_sum _ fun j hj => ((e.cont j hj).smul continuous_const).continuousOn)).norm.pow 2).integrableOn_compact Bc
  have i₃ : ∀ j ∈ F, IntegrableOn (fun q => (starRingEnd ℂ) (g j q) • Ψ q) B := fun j hj => ((cc.comp (e.cont j hj)).continuousOn.smul cΨ).integrableOn_compact Bc
  have i₄ : ∀ i ∈ F, ∀ j ∈ F, IntegrableOn (fun q => (starRingEnd ℂ) (g i q) * g j q) B := fun i hi j hj => ((cc.comp (e.cont i hi)).mul (e.cont j hj)).continuousOn.integrableOn_compact Bc
  have a₃ : ∀ j ∈ F, ∫ q in B, (⟪w j, (starRingEnd ℂ) (g j q) • Ψ q⟫_ℂ).re = (⟪w j, said (g j) Ψ⟫_ℂ).re := fun j hj => by
    have t : said (g j) Ψ = ∫ q in B, (starRingEnd ℂ) (g j q) • Ψ q := (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by rw [e.out j hj q hq]; simp).symm
    rw [t]
    exact (Complex.reCLM.comp ((innerSL ℂ (w j)).restrictScalars ℝ)).integral_comp_comm (i₃ j hj)
  have a₄ : ∀ i ∈ F, ∀ j ∈ F, ∫ q in B, ((starRingEnd ℂ) (g i q) * g j q * ⟪w i, w j⟫_ℂ).re = ((∫ q, (starRingEnd ℂ) (g i q) * g j q) * ⟪w i, w j⟫_ℂ).re := fun i hi j hj => by
    have t : ∫ q, (starRingEnd ℂ) (g i q) * g j q = ∫ q in B, (starRingEnd ℂ) (g i q) * g j q := (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by rw [e.out j hj q hq, mul_zero]).symm
    rw [t, ← integral_mul_const]
    exact Complex.reCLM.integral_comp_comm ((i₄ i hi j hj).mul_const _)
  have j₃ : ∀ j ∈ F, IntegrableOn (fun q => (⟪w j, (starRingEnd ℂ) (g j q) • Ψ q⟫_ℂ).re) B := fun j hj => (Complex.reCLM.comp ((innerSL ℂ (w j)).restrictScalars ℝ)).integrable_comp (i₃ j hj)
  have j₄ : ∀ i ∈ F, ∀ j ∈ F, IntegrableOn (fun q => ((starRingEnd ℂ) (g i q) * g j q * ⟪w i, w j⟫_ℂ).re) B := fun i hi j hj => Complex.reCLM.integrable_comp ((i₄ i hi j hj).mul_const _)
  rw [part, ← integral_sub i₁ i₂]
  simp only [point]
  rw [integral_sub ((integrable_finset_sum _ j₃).const_mul 2) (integrable_finset_sum _ fun i hi => integrable_finset_sum _ (j₄ i hi)), integral_const_mul, integral_finset_sum _ j₃, integral_finset_sum _ fun i hi => integrable_finset_sum _ (j₄ i hi), taken]
  congr 1
  · rw [Finset.sum_congr rfl a₃]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finset_sum _ (j₄ i hi)]
    exact Finset.sum_congr rfl (a₄ i hi)

omit [CompleteSpace W] in
/-- What a question has in common with itself. -/
theorem Exclude.self (e : Exclude B F g ν s) : ∀ i ∈ F, ∫ q, (starRingEnd ℂ) (g i q) * g i q = ν i := fun i hi => by
  rw [← e.full i hi]
  refine Eq.trans (integral_congr_ae (.of_forall fun q => ?_)) (integral_ofReal (𝕜 := ℂ))
  simp only
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

/-- **No answers account for more than the sum of the single parts**, up to `σ`. -/
theorem part_le (Bc : IsCompact B) (e : Exclude B F g ν s) (s0 : 0 ≤ s) (hσ : ((F.card : ℝ) - 1) * s ≤ σ) (σ1 : σ < 1) (cΨ : ContinuousOn Ψ B) (w : α → W) :
    part B F g Ψ w ≤ 1 / (1 - σ) * ∑ j ∈ F, ‖said (g j) Ψ‖ ^ 2 / ν j := by
  rw [part_taken Bc e cΨ]
  exact taken_le e.self e.pos s0 e.few hσ σ1 _ w

/-- **The answers that the state gives account for at least the sum of the single parts**, up to `σ`. -/
theorem le_part (Bc : IsCompact B) (e : Exclude B F g ν s) (s0 : 0 ≤ s) (hσ : ((F.card : ℝ) - 1) * s ≤ σ) (cΨ : ContinuousOn Ψ B) :
    (1 - σ) * ∑ j ∈ F, ‖said (g j) Ψ‖ ^ 2 / ν j ≤ part B F g Ψ fun j => (((ν j)⁻¹ : ℝ) : ℂ) • said (g j) Ψ := by
  rw [part_taken Bc e cΨ]
  exact le_taken e.self e.pos s0 e.few hσ _

/-- **The chances add.** The largest part of the state that the answers to all questions in `F` can account for together lies between `1 - σ` and `1 / (1 - σ)` times the sum of the single parts. -/
theorem most_add (Bc : IsCompact B) (e : Exclude B F g ν s) (s0 : 0 ≤ s) (hσ : ((F.card : ℝ) - 1) * s ≤ σ) (σ1 : σ < 1) (cΨ : ContinuousOn Ψ B) :
    (1 - σ) * ∑ j ∈ F, ‖said (g j) Ψ‖ ^ 2 / ν j ≤ most B F g Ψ ∧ most B F g Ψ ≤ 1 / (1 - σ) * ∑ j ∈ F, ‖said (g j) Ψ‖ ^ 2 / ν j :=
  ⟨(le_part Bc e s0 hσ cΨ).trans (le_ciSup (f := part B F g Ψ) ⟨_, by rintro _ ⟨w, rfl⟩; exact part_le Bc e s0 hσ σ1 cΨ w⟩ _), ciSup_le (part_le Bc e s0 hσ σ1 cΨ)⟩

omit [CompleteSpace W] in
/-- Fewer questions of the same kind. -/
theorem Exclude.fewer (e : Exclude B F g ν s) {G : Finset α} (h : G ⊆ F) : Exclude B G g ν s :=
  ⟨fun i hi => e.cont i (h hi), fun i hi => e.out i (h hi), fun i hi => e.full i (h hi), fun i hi => e.pos i (h hi), fun i hi j hj => e.few i (h hi) j (h hj)⟩

/-- **One question alone**: the largest part is exactly the square of the answer, divided by `ν j`. -/
theorem most_one (Bc : IsCompact B) (e : Exclude B F g ν s) (cΨ : ContinuousOn Ψ B) {j : α} (hj : j ∈ F) : most B {j} g Ψ = ‖said (g j) Ψ‖ ^ 2 / ν j := by
  have e' : Exclude B {j} g ν 0 := by
    have := e.fewer (Finset.singleton_subset_iff.mpr hj)
    exact ⟨this.cont, this.out, this.full, this.pos, fun i hi k hk n => absurd ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hk).symm) n⟩
  have := most_add Bc e' le_rfl (σ := 0) (by simp) one_pos cΨ
  simp only [Finset.sum_singleton, sub_zero, div_one, one_mul] at this
  exact le_antisymm this.2 this.1

/-- The single parts together are at most the whole state, up to `σ`. -/
theorem sum_le_whole (Bc : IsCompact B) (e : Exclude B F g ν s) (s0 : 0 ≤ s) (hσ : ((F.card : ℝ) - 1) * s ≤ σ) (cΨ : ContinuousOn Ψ B) :
    (1 - σ) * ∑ j ∈ F, ‖said (g j) Ψ‖ ^ 2 / ν j ≤ ∫ q in B, ‖Ψ q‖ ^ 2 :=
  (le_part Bc e s0 hσ cΨ).trans (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _))

/-- **After one answer the others are gone.** `g j • (x / ν j)` is the state after the answer yes to the question `j`, where `x` is what the state says. The question `j` gets the same answer `x` again. Any other question `i` gets an answer of at most `s` times the length of `x`, in the units `√(ν i)` and `√(ν j)`. -/
theorem after (e : Exclude B F g ν s) {j : α} (hj : j ∈ F) (x : W) :
    said (g j) (fun q => g j q • (((ν j)⁻¹ : ℝ) : ℂ) • x) = x ∧ ∀ i ∈ F, i ≠ j → ‖said (g i) fun q => g j q • (((ν j)⁻¹ : ℝ) : ℂ) • x‖ / √(ν i) ≤ s * (‖x‖ / √(ν j)) := by
  have n := e.pos j hj
  have a : ∀ i, said (g i) (fun q => g j q • (((ν j)⁻¹ : ℝ) : ℂ) • x) = (∫ q, (starRingEnd ℂ) (g i q) * g j q) • (((ν j)⁻¹ : ℝ) : ℂ) • x := fun i => by
    rw [said, ← integral_smul_const]
    simp only [smul_smul, mul_assoc]
  refine ⟨?_, fun i hi ij => ?_⟩
  · rw [a, e.self j hj, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ n.ne', Complex.ofReal_one, one_smul]
  · have m := e.pos i hi
    rw [a, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr n), div_le_iff₀ (Real.sqrt_pos.mpr m)]
    refine (mul_le_mul_of_nonneg_right (e.few i hi j hj ij) (by positivity)).trans_eq ?_
    have : (ν j)⁻¹ = (√(ν j))⁻¹ * (√(ν j))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt n.le]
    rw [this]
    have := (Real.sqrt_pos.mpr n).ne'
    field_simp
end

#print axioms pairs
#print axioms nearly
#print axioms taken_le
#print axioms le_taken
#print axioms point
#print axioms part_taken
#print axioms Exclude.self
#print axioms part_le
#print axioms le_part
#print axioms most_add
#print axioms Exclude.fewer
#print axioms most_one
#print axioms sum_le_whole
#print axioms after
end Separateanswers
