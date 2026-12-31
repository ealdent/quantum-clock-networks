import Happens
import Evenhanded
import Waveclocks
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/- **In nearly every state that never changes, nothing happens.** Take all states with one energy. They are the states `∑ i, x i • u i` with amplitudes `x`, for a list `u` of states of this energy at right angles. Choose the amplitudes evenly. Then a thing that is not the clock is connected with the steps of the hand only by about `1 / √D`, where `D` is the number of states in the list. So in the history that the clock makes, the thing shows the same at all times, up to about `K / √D`. -/
namespace Uneventful
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory ContinuousLinearMap Happens

section fair
variable {ι : Type*}

/-- A quarter turn of the amplitude `i`. The other amplitudes stay. -/
def quarter [DecidableEq ι] (i : ι) (x : ι → ℂ) : ι → ℂ := Function.update x i (Complex.I * x i)

theorem quarter_at [DecidableEq ι] (i : ι) (x : ι → ℂ) (k : ι) : quarter i x k = if k = i then Complex.I * x k else x k := by
  unfold quarter
  by_cases h : k = i
  · subst h
    simp
  · simp [h]

theorem quarter_continuous [DecidableEq ι] (i : ι) : Continuous (quarter i) := continuous_id.update i (continuous_const.mul (continuous_apply i))

theorem exchange_continuous (σ : Equiv.Perm ι) : Continuous fun x : ι → ℂ => x ∘ σ := continuous_pi fun k => continuous_apply (σ k)

/-- **An even choice of amplitudes.** `ν` is an average over lists of amplitudes.

* `unit`: the squares of the amplitudes add up to one.
* `turn`: a quarter turn of one amplitude does not change the average.
* `swap`: exchanging two amplitudes does not change the average. -/
structure Fair [Fintype ι] [DecidableEq ι] (ν : Measure (ι → ℂ)) : Prop where
  unit : ∀ᵐ x ∂ν, ∑ i, ‖x i‖ ^ 2 = 1
  turn : ∀ i, ν.map (quarter i) = ν
  swap : ∀ i j, ν.map (fun x => x ∘ Equiv.swap i j) = ν

theorem short [Fintype ι] {x : ι → ℂ} (hx : ∑ i, ‖x i‖ ^ 2 = 1) (i : ι) : ‖x i‖ ≤ 1 := by
  have := Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hx] at this
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp this

/-- The product of four amplitudes that the proof needs. -/
noncomputable def four (i j k l : ι) (x : ι → ℂ) : ℂ := conj (x i) * x j * (x k * conj (x l))

theorem four_continuous (i j k l : ι) : Continuous (four i j k l) :=
  ((Complex.continuous_conj.comp (continuous_apply i)).mul (continuous_apply j)).mul ((continuous_apply k).mul (Complex.continuous_conj.comp (continuous_apply l)))

variable [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℂ)} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Fair.turned (h : Fair ν) (i : ι) {F : (ι → ℂ) → G} (hF : Continuous F) : ∫ x, F (quarter i x) ∂ν = ∫ x, F x ∂ν := by
  have e := integral_map (μ := ν) (quarter_continuous i).aemeasurable (f := F) hF.aestronglyMeasurable
  rw [h.turn i] at e
  exact e.symm

/-- An even choice does not change if the amplitudes are exchanged in any way. -/
theorem Fair.permuted (h : Fair ν) (σ : Equiv.Perm ι) {F : (ι → ℂ) → G} (hF : Continuous F) : ∫ x, F (x ∘ σ) ∂ν = ∫ x, F x ∂ν := by
  have all : ∀ F : (ι → ℂ) → G, Continuous F → ∫ x, F (x ∘ σ) ∂ν = ∫ x, F x ∂ν := by
    refine Equiv.Perm.swap_induction_on σ (fun _ _ => rfl) fun τ a b _ ih F hF => ?_
    have c : Continuous fun y : ι → ℂ => F (y ∘ τ) := hF.comp (exchange_continuous τ)
    have e := integral_map (μ := ν) (exchange_continuous (Equiv.swap a b)).aemeasurable (f := fun y => F (y ∘ τ)) c.aestronglyMeasurable
    rw [h.swap a b] at e
    exact e.symm.trans (ih F hF)
  exact all F hF

theorem four_integrable [IsFiniteMeasure ν] (h : Fair ν) (i j k l : ι) : Integrable (four i j k l) ν :=
  Integrable.of_bound (four_continuous i j k l).aestronglyMeasurable 1 (h.unit.mono fun x hx => by
    rw [four, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    exact mul_le_one₀ (mul_le_one₀ (short hx i) (norm_nonneg _) (short hx j)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_le_one₀ (short hx k) (norm_nonneg _) (short hx l)))

/-- **Different pairs of amplitudes have nothing to do with each other on average.** -/
theorem Fair.apart (h : Fair ν) {i j k l : ι} (ij : i ≠ j) (kl : k ≠ l) (ne : ¬(i = k ∧ j = l)) : ∫ x, four i j k l x ∂ν = 0 := by
  have out : ∀ {c : ℂ}, c - 1 ≠ 0 → c * ∫ x, four i j k l x ∂ν = ∫ x, four i j k l x ∂ν → ∫ x, four i j k l x ∂ν = 0 := fun {c} hc e => by
    have : (c - 1) * ∫ x, four i j k l x ∂ν = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left hc
  by_cases ik : i = k
  · have jl : j ≠ l := fun e => ne ⟨ik, e⟩
    subst ik
    have e := h.turned j (four_continuous i j i l)
    have p : ∀ x, four i j i l (quarter j x) = Complex.I * four i j i l x := fun x => by
      simp only [four, quarter_at, if_neg ij, if_pos, if_neg (Ne.symm jl)]
      ring
    simp only [p] at e
    rw [integral_const_mul] at e
    refine out (fun z => ?_) e
    have := congrArg Complex.im z
    simp at this
  · have e := h.turned i (four_continuous i j k l)
    by_cases li : l = i
    · subst li
      have p : ∀ x, four l j k l (quarter l x) = (-1 : ℂ) * four l j k l x := fun x => by
        simp only [four, quarter_at, if_pos, if_neg (Ne.symm ij), if_neg (Ne.symm ik), map_mul, Complex.conj_I]
        linear_combination (conj (x l) * x j * x k * conj (x l)) * Complex.I_mul_I
      simp only [p] at e
      rw [integral_const_mul] at e
      exact out (by norm_num) e
    · have p : ∀ x, four i j k l (quarter i x) = (-Complex.I) * four i j k l x := fun x => by
        simp only [four, quarter_at, if_pos, if_neg (Ne.symm ij), if_neg (Ne.symm ik), if_neg li, map_mul, Complex.conj_I]
        ring
      simp only [p] at e
      rw [integral_const_mul] at e
      refine out (fun z => ?_) e
      have := congrArg Complex.im z
      simp at this

theorem two_integrable [IsFiniteMeasure ν] (h : Fair ν) (i j : ι) : Integrable (fun x : ι → ℂ => ‖x i‖ ^ 2 * ‖x j‖ ^ 2) ν :=
  Integrable.of_bound (((continuous_apply i).norm.pow 2).mul ((continuous_apply j).norm.pow 2)).aestronglyMeasurable 1 (h.unit.mono fun x hx => by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (short hx i)) (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (short hx j)))

/-- All pairs of different amplitudes are alike. -/
theorem Fair.alike (h : Fair ν) {i j k l : ι} (ij : i ≠ j) (kl : k ≠ l) : ∫ x, ‖x i‖ ^ 2 * ‖x j‖ ^ 2 ∂ν = ∫ x, ‖x k‖ ^ 2 * ‖x l‖ ^ 2 ∂ν := by
  have tl : Equiv.swap k i l ≠ i := fun e => kl ((Equiv.swap k i).injective (e.trans (Equiv.swap_apply_left k i).symm)).symm
  have e := h.permuted (Equiv.swap (Equiv.swap k i l) j * Equiv.swap k i) (F := fun x => ‖x k‖ ^ 2 * ‖x l‖ ^ 2) (((continuous_apply k).norm.pow 2).mul ((continuous_apply l).norm.pow 2))
  rw [← e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, Equiv.Perm.coe_mul, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm tl) ij]

/-- **Two different amplitudes are both large only rarely.** The mean of the product of their squares is at most `1 / (D (D - 1))`. -/
theorem Fair.few [IsProbabilityMeasure ν] (h : Fair ν) {i j : ι} (ij : i ≠ j) : Fintype.card ι * (Fintype.card ι - 1) * ∫ x, ‖x i‖ ^ 2 * ‖x j‖ ^ 2 ∂ν ≤ 1 := by
  have s : ∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ x, ‖x p.1‖ ^ 2 * ‖x p.2‖ ^ 2 ∂ν = Fintype.card ι * (Fintype.card ι - 1) * ∫ x, ‖x i‖ ^ 2 * ‖x j‖ ^ 2 ∂ν := by
    rw [Finset.sum_congr rfl fun p hp => h.alike (Finset.mem_offDiag.mp hp).2.2 ij, Finset.sum_const, Finset.offDiag_card, Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  rw [← s, ← integral_finset_sum _ fun p _ => two_integrable h p.1 p.2]
  have b : ∫ x : ι → ℂ, (1 : ℝ) ∂ν = 1 := by simp
  rw [← b]
  refine integral_mono_ae (integrable_finset_sum _ fun p _ => two_integrable h p.1 p.2) (integrable_const _) (h.unit.mono fun x hx => ?_)
  calc ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖x p.1‖ ^ 2 * ‖x p.2‖ ^ 2 ≤ ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι), ‖x p.1‖ ^ 2 * ‖x p.2‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩) fun p _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = (∑ i, ‖x i‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := by rw [Finset.sum_product, Finset.sum_mul_sum]
    _ = 1 := by rw [hx, mul_one]

end fair

section states
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The state with the amplitudes `x` in the list `u`. -/
noncomputable def state (u : ι → V) (x : ι → ℂ) : V := ∑ i, x i • u i

theorem state_continuous (u : ι → V) : Continuous (state u) := continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

theorem state_norm {u : ι → V} (hu : Orthonormal ℂ u) (x : ι → ℂ) : ‖state u x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have e : ((‖state u x‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    have m : ⟪state u x, state u x⟫_ℂ = ∑ i, conj (x i) * x i := hu.inner_sum x x Finset.univ
    have n : ∑ i, conj (x i) * x i = ((‖state u x‖ : ℝ) : ℂ) ^ 2 := m.symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (state u x))
    push_cast
    rw [← n]
    exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' (x i)
  exact_mod_cast e

/-- If all states of the list never change and have one energy, the same holds for every state made from them. -/
theorem state_rest {F : Type*} [FunLike F V V] [LinearMapClass F ℂ V V] {u : ι → V} {U : F} {p : ℂ} (h : ∀ i, U (u i) = p • u i) (x : ι → ℂ) : U (state u x) = p • state u x := by
  simp only [state, map_sum, map_smul, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem form (u : ι → V) (A : V →L[ℂ] V) (x : ι → ℂ) : ⟪state u x, A (state u x)⟫_ℂ = ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι), ⟪u p.1, A (u p.2)⟫_ℂ * (conj (x p.1) * x p.2) := by
  simp only [state, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq ι] {ν : Measure (ι → ℂ)}

theorem form_integrable [IsFiniteMeasure ν] (h : Fair ν) {u : ι → V} (hu : Orthonormal ℂ u) (A : V →L[ℂ] V) : Integrable (fun x => ‖⟪state u x, A (state u x)⟫_ℂ‖ ^ 2) ν :=
  Integrable.of_bound (((state_continuous u).inner (A.continuous.comp (state_continuous u))).norm.pow 2).aestronglyMeasurable (‖A‖ ^ 2) (h.unit.mono fun x hx => by
    have one : ‖state u x‖ = 1 := by
      have := state_norm hu x
      rw [hx] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖⟪state u x, A (state u x)⟫_ℂ‖ ≤ ‖state u x‖ * ‖A (state u x)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖A‖ * 1) := by
        rw [one]
        exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans_eq (by rw [one])) zero_le_one
      _ = ‖A‖ := by ring)

/-- **The mean square of what a thing shows, exactly.** `A` is any operator with `⟪u i, A (u i)⟫ = 0` for every state of the list `u`, and the amplitudes are chosen evenly. Then the mean of `|⟪Φ, A Φ⟫| ^ 2` is the sum over the pairs of different states of `|⟪u i, A (u j)⟫| ^ 2` times the mean of `|x i| ^ 2 |x j| ^ 2`. -/
theorem mean_form [IsFiniteMeasure ν] (h : Fair ν) (u : ι → V) (A : V →L[ℂ] V) (diag : ∀ i, ⟪u i, A (u i)⟫_ℂ = 0) :
    ∫ x, ‖⟪state u x, A (state u x)⟫_ℂ‖ ^ 2 ∂ν = ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 * ∫ x, ‖x p.1‖ ^ 2 * ‖x p.2‖ ^ 2 ∂ν := by
  set O := (Finset.univ : Finset ι).offDiag with hO
  set a : ι × ι → ℂ := fun p => ⟪u p.1, A (u p.2)⟫_ℂ with ha
  have off : ∀ p ∈ O, p.1 ≠ p.2 := fun p hp => (Finset.mem_offDiag.mp hp).2.2
  have f : ∀ x, ⟪state u x, A (state u x)⟫_ℂ = ∑ p ∈ O, a p * (conj (x p.1) * x p.2) := fun x => by
    rw [form]
    refine (Finset.sum_subset (fun p _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩) fun p _ hp => ?_).symm
    have e : p.1 = p.2 := by
      by_contra n
      exact hp (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, n⟩)
    rw [e, diag, zero_mul]
  have sq : ∀ x, ((‖⟪state u x, A (state u x)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ O, ∑ q ∈ O, a p * conj (a q) * four p.1 p.2 q.1 q.2 x := fun x => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', f, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [four, map_mul, Complex.conj_conj]
    ring
  have key : ((∫ x, ‖⟪state u x, A (state u x)⟫_ℂ‖ ^ 2 ∂ν : ℝ) : ℂ) = ((∑ p ∈ O, ‖a p‖ ^ 2 * ∫ x, ‖x p.1‖ ^ 2 * ‖x p.2‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [sq]
    rw [integral_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => (four_integrable h _ _ _ _).const_mul _]
    push_cast
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finset_sum _ fun q _ => (four_integrable h _ _ _ _).const_mul _, Finset.sum_eq_single p (fun q hq qp => ?_) fun n => absurd hp n]
    · rw [integral_const_mul, Complex.mul_conj', ← integral_complex_ofReal]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [four]
      push_cast
      rw [← Complex.conj_mul' (x p.1), ← Complex.mul_conj' (x p.2)]
      ring
    · rw [integral_const_mul, h.apart (off p hp) (off q hq) fun e => qp (Prod.ext e.1.symm e.2.symm), mul_zero]
  exact Complex.ofReal_injective key

/-- **The same with one number for the average.** All pairs of different amplitudes are alike. So the mean of `|⟪Φ, A Φ⟫| ^ 2` is the mean of `|x i| ^ 2 |x j| ^ 2` for one pair `i ≠ j`, times the sum over the pairs of different states of `|⟪u p, A (u q)⟫| ^ 2`. By `Fair.few` the first number is at most `1 / (D (D - 1))`. -/
theorem mean_exact [IsFiniteMeasure ν] (h : Fair ν) (u : ι → V) (A : V →L[ℂ] V) (diag : ∀ i, ⟪u i, A (u i)⟫_ℂ = 0) {i j : ι} (ij : i ≠ j) : ∫ x, ‖⟪state u x, A (state u x)⟫_ℂ‖ ^ 2 ∂ν = (∫ x, ‖x i‖ ^ 2 * ‖x j‖ ^ 2 ∂ν) * ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 := by
  rw [mean_form h u A diag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => by rw [h.alike (Finset.mem_offDiag.mp hp).2.2 ij, mul_comm]

/-- **A thing that connects no state of the list with itself shows nearly nothing in nearly all states.** `u` is a list of `D ≥ 2` states at right angles. The amplitudes are chosen evenly (`Fair`). `A` is any operator with `⟪u i, A (u i)⟫ = 0` for every state of the list. Then the mean of `|⟪Φ, A Φ⟫| ^ 2` over the states `Φ` is at most `‖A‖ ^ 2 / (D - 1)`. -/
theorem seldom [IsProbabilityMeasure ν] (h : Fair ν) (two : 2 ≤ Fintype.card ι) {u : ι → V} (hu : Orthonormal ℂ u) (A : V →L[ℂ] V) (diag : ∀ i, ⟪u i, A (u i)⟫_ℂ = 0) :
    ∫ x, ‖⟪state u x, A (state u x)⟫_ℂ‖ ^ 2 ∂ν ≤ ‖A‖ ^ 2 / (Fintype.card ι - 1) := by
  have D2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  have m : ∀ p ∈ (Finset.univ : Finset ι).offDiag, ∫ x, ‖x p.1‖ ^ 2 * ‖x p.2‖ ^ 2 ∂ν ≤ 1 / (Fintype.card ι * (Fintype.card ι - 1)) := fun p hp => by
    rw [le_div_iff₀' (by nlinarith)]
    exact h.few (Finset.mem_offDiag.mp hp).2.2
  have all : ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 ≤ Fintype.card ι * ‖A‖ ^ 2 := by
    calc ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 ≤ ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι), ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩) fun p _ _ => sq_nonneg _
      _ = ∑ j, ∑ i, ‖⟪u i, A (u j)⟫_ℂ‖ ^ 2 := by rw [Finset.sum_product, Finset.sum_comm]
      _ ≤ ∑ _j : ι, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ => (hu.sum_inner_products_le (A (u j))).trans (pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans_eq (by rw [hu.1 j, mul_one])) 2)
      _ = Fintype.card ι * ‖A‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mean_form h u A diag]
  calc ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 * ∫ x, ‖x p.1‖ ^ 2 * ‖x p.2‖ ^ 2 ∂ν
      ≤ ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 * (1 / (Fintype.card ι * (Fintype.card ι - 1))) := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (m p hp) (sq_nonneg _)
    _ = (∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2) * (1 / (Fintype.card ι * (Fintype.card ι - 1))) := (Finset.sum_mul _ _ _).symm
    _ ≤ Fintype.card ι * ‖A‖ ^ 2 * (1 / (Fintype.card ι * (Fintype.card ι - 1))) := mul_le_mul_of_nonneg_right all (one_div_nonneg.mpr (by nlinarith))
    _ = ‖A‖ ^ 2 / (Fintype.card ι - 1) := by
      have : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
      field_simp

end states

section clock
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {b B : V →L[ℂ] V} {v Φ : V} {K : ℕ} {z : ℂ}

/-- **A state with a definite number of steps.** The hand can be set back `n` times to reach it from some state, and `n + 1` steps of the hand leave nothing of it. In a wave these are the states with exactly `n` quanta in the wave. -/
def Counted (b : V →L[ℂ] V) (v : V) : Prop := ∃ (n : ℕ) (w : V), v = (adjoint b ^ n) w ∧ (b ^ (n + 1)) v = 0

theorem adjoint_pow (b : V →L[ℂ] V) (n : ℕ) : adjoint b ^ n = adjoint (b ^ n) := by rw [← star_eq_adjoint, ← star_eq_adjoint, star_pow]

/-- In a state with a definite number of steps, a thing that leaves the hand alone is not connected with any number of steps forward. -/
theorem Counted.forth (h : Counted b v) (com : B * b = b * B) {d : ℕ} (d0 : d ≠ 0) : ⟪v, B ((b ^ d) v)⟫_ℂ = 0 := by
  obtain ⟨n, w, e, z⟩ := h
  have o : b ^ n * (B * b ^ d) = B * (b ^ (d - 1) * b ^ (n + 1)) := by
    rw [← mul_assoc, ← ((show Commute B b from com).pow_right n).eq, mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega
  calc ⟪v, B ((b ^ d) v)⟫_ℂ = ⟪adjoint (b ^ n) w, B ((b ^ d) v)⟫_ℂ := by rw [← adjoint_pow, ← e]
    _ = ⟪w, (b ^ n * (B * b ^ d)) v⟫_ℂ := adjoint_inner_left _ _ _
    _ = ⟪w, B ((b ^ (d - 1)) ((b ^ (n + 1)) v))⟫_ℂ := by rw [o]; rfl
    _ = 0 := by rw [z, map_zero, map_zero, inner_zero_right]

/-- The same for steps back, if the thing also leaves alone the hand that is set back. -/
theorem Counted.back (h : Counted b v) (com : B * adjoint b = adjoint b * B) {d : ℕ} (d0 : d ≠ 0) : ⟪(b ^ d) v, B v⟫_ℂ = 0 := by
  obtain ⟨n, w, e, z⟩ := h
  have o : b ^ n * b ^ d = b ^ (d - 1) * b ^ (n + 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have c : B (adjoint (b ^ n) w) = adjoint (b ^ n) (B w) := by
    rw [← adjoint_pow]
    exact congrArg (fun T : V →L[ℂ] V => T w) ((show Commute B (adjoint b) from com).pow_right n).eq
  calc ⟪(b ^ d) v, B v⟫_ℂ = ⟪(b ^ d) v, adjoint (b ^ n) (B w)⟫_ℂ := by rw [← c, ← adjoint_pow, ← e]
    _ = ⟪(b ^ n * b ^ d) v, B w⟫_ℂ := adjoint_inner_right _ _ _
    _ = ⟪(b ^ (d - 1)) ((b ^ (n + 1)) v), B w⟫_ℂ := by rw [o]; rfl
    _ = 0 := by rw [z, map_zero, inner_zero_left]

/-- The operator whose mean in a state is the connection `tie` of the thing `B` with the steps of the hand. -/
noncomputable def link (b B : V →L[ℂ] V) (l m : ℕ) : V →L[ℂ] V := if l ≤ m then B * b ^ (m - l) else adjoint (b ^ (l - m)) * B

theorem tie_link (b B : V →L[ℂ] V) (Φ : V) (l m : ℕ) : tie b B Φ l m = ⟪Φ, link b B l m Φ⟫_ℂ := by
  unfold tie link
  split_ifs
  · rfl
  · exact (adjoint_inner_right _ _ _).symm

theorem link_small (small : ‖b‖ ≤ 1) (B : V →L[ℂ] V) (l m : ℕ) : ‖link b B l m‖ ≤ ‖B‖ := by
  have p : ∀ k : ℕ, ‖b ^ k‖ ≤ 1 := fun k => by
    induction k with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ k ih => rw [pow_succ]; exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) small)
  unfold link
  split_ifs
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (p _))
  · refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact p _

theorem link_none (h : Counted b v) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) {l m : ℕ} (lm : l ≠ m) : ⟪v, link b B l m v⟫_ℂ = 0 := by
  rw [← tie_link, tie]
  split_ifs
  · exact h.forth com (by omega)
  · exact h.back com' (by omega)

/-- **How much a thing can change in the history of a clock.** The sum of the sizes of its connections with the steps of the hand, as they enter `Happens.course`. -/
noncomputable def stir (b B : V →L[ℂ] V) (Φ : V) (K : ℕ) : ℝ := (K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, ‖tie b B Φ l m‖

/-- The same with squares. It is at least the square of `stir`. -/
noncomputable def toss (b B : V →L[ℂ] V) (Φ : V) (K : ℕ) : ℝ := ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, ‖tie b B Φ l m‖ ^ 2

omit [CompleteSpace V] in
theorem stir_nonneg (b B : V →L[ℂ] V) (Φ : V) (K : ℕ) : 0 ≤ stir b B Φ K := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

omit [CompleteSpace V] in
/-- **What the thing shows never differs from its mean by more than `stir`**, at any time on the dial. -/
theorem calm (b B : V →L[ℂ] V) (Φ : V) (hK : K ≠ 0) (hz : ‖z‖ = 1) : ‖course b B Φ K z - ⟪Φ, B Φ⟫_ℂ‖ ≤ stir b B Φ K := by
  have k0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have split : ∀ l ∈ Finset.range K, ∑ m ∈ Finset.range K, z ^ l * conj z ^ m * tie b B Φ l m = ⟪Φ, B Φ⟫_ℂ + ∑ m ∈ (Finset.range K).erase l, z ^ l * conj z ^ m * tie b B Φ l m := fun l hl => by
    rw [← Finset.add_sum_erase _ _ hl, ← mul_pow, zz, one_pow, one_mul, tie, if_pos le_rfl, Nat.sub_self, pow_zero, ContinuousLinearMap.one_apply]
  have e : course b B Φ K z - ⟪Φ, B Φ⟫_ℂ = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, z ^ l * conj z ^ m * tie b B Φ l m := by
    rw [course, Finset.sum_congr rfl split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ k0, add_sub_cancel_left]
  rw [e, stir, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg K))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))
  rw [norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, hz, one_pow, one_pow, one_mul, one_mul]

theorem sum_sq_le {α : Type*} (s : Finset α) (f : α → ℝ) : (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa [mul_comm] using this

omit [CompleteSpace V] in
theorem stir_sq (b B : V →L[ℂ] V) (Φ : V) (K : ℕ) : stir b B Φ K ^ 2 ≤ toss b B Φ K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [stir, toss]
  have k0 : (0 : ℝ) < K := by exact_mod_cast hK
  have inner : ∀ l ∈ Finset.range K, (∑ m ∈ (Finset.range K).erase l, ‖tie b B Φ l m‖) ^ 2 ≤ K * ∑ m ∈ (Finset.range K).erase l, ‖tie b B Φ l m‖ ^ 2 := fun l _ => by
    refine (sum_sq_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact_mod_cast (Finset.card_erase_le).trans_eq (Finset.card_range K)
  have outer := sum_sq_le (Finset.range K) fun l => ∑ m ∈ (Finset.range K).erase l, ‖tie b B Φ l m‖
  rw [Finset.card_range] at outer
  have total := outer.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum inner) k0.le)
  rw [← Finset.mul_sum] at total
  rw [stir, toss, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ (K : ℝ) * (K * ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, ‖tie b B Φ l m‖ ^ 2) := total
    _ = _ := by ring

end clock

section rare
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℂ)} [IsProbabilityMeasure ν] {b B : V →L[ℂ] V} {u : ι → V} {K : ℕ}

/-- **A thing is hardly connected with the steps of the hand, in nearly all states.** `u` is a list of `D ≥ 2` states at right angles, and each of them has a definite number of steps of the hand `b` (`Counted`). The amplitudes are chosen evenly (`Fair`). The hand has `‖b‖ ≤ 1`, and `B` commutes with it. Then for every number `d ≥ 1` of steps, the mean of `|⟪Φ, B b^d Φ⟫| ^ 2` over the states `Φ` is at most `‖B‖ ^ 2 / (D - 1)`. -/
theorem unconnected (h : Fair ν) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (com : B * b = b * B) {d : ℕ} (d0 : d ≠ 0) :
    ∫ x, ‖⟪state u x, B ((b ^ d) (state u x))⟫_ℂ‖ ^ 2 ∂ν ≤ ‖B‖ ^ 2 / (Fintype.card ι - 1) := by
  have D2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  refine (seldom h two hu (B * b ^ d) fun i => (steps i).forth com d0).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by linarith))
  have := link_small small B 0 d
  rwa [link, if_pos (Nat.zero_le d), Nat.sub_zero] at this

/-- The same for all the connections that enter `Happens.course`, forwards and backwards. Here `B` also commutes with the adjoint of the hand. -/
theorem untied (h : Fair ν) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) {l m : ℕ} (lm : l ≠ m) :
    ∫ x, ‖tie b B (state u x) l m‖ ^ 2 ∂ν ≤ ‖B‖ ^ 2 / (Fintype.card ι - 1) := by
  have D2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  simp only [tie_link]
  exact (seldom h two hu (link b B l m) fun i => link_none (steps i) com com' lm).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (link_small small B l m) 2) (by linarith))

theorem toss_integrable (h : Fair ν) (hu : Orthonormal ℂ u) (b B : V →L[ℂ] V) (K : ℕ) : Integrable (fun x => toss b B (state u x) K) ν := by
  simp only [toss, tie_link]
  exact integrable_finset_sum _ fun l _ => integrable_finset_sum _ fun m _ => form_integrable h hu _

theorem toss_mean (h : Fair ν) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (K : ℕ) :
    ∫ x, toss b B (state u x) K ∂ν ≤ K ^ 2 * ‖B‖ ^ 2 / (Fintype.card ι - 1) := by
  have D2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  have c0 : 0 ≤ ‖B‖ ^ 2 / (Fintype.card ι - 1) := div_nonneg (sq_nonneg _) (by linarith)
  have I : ∀ l m : ℕ, Integrable (fun x => ‖tie b B (state u x) l m‖ ^ 2) ν := fun l m => by
    simp only [tie_link]
    exact form_integrable h hu _
  simp only [toss]
  rw [integral_finset_sum _ fun l _ => integrable_finset_sum _ fun m _ => I l m]
  calc ∑ l ∈ Finset.range K, ∫ x, ∑ m ∈ (Finset.range K).erase l, ‖tie b B (state u x) l m‖ ^ 2 ∂ν
      = ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, ∫ x, ‖tie b B (state u x) l m‖ ^ 2 ∂ν := Finset.sum_congr rfl fun l _ => integral_finset_sum _ fun m _ => I l m
    _ ≤ ∑ l ∈ Finset.range K, ∑ _m ∈ (Finset.range K).erase l, ‖B‖ ^ 2 / (Fintype.card ι - 1) := Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m hm => untied h two hu steps small com com' (Finset.ne_of_mem_erase hm).symm
    _ ≤ ∑ _l ∈ Finset.range K, K * (‖B‖ ^ 2 / (Fintype.card ι - 1)) := Finset.sum_le_sum fun l _ => by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ c0
      exact_mod_cast (Finset.card_erase_le).trans_eq (Finset.card_range K)
    _ = K ^ 2 * ‖B‖ ^ 2 / (Fintype.card ι - 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- **On average over the states, a thing changes little in the history of the clock.** The assumptions are those of `untied`: a list `u` of `D ≥ 2` states at right angles, each with a definite number of steps of the hand `b`, amplitudes chosen evenly, `‖b‖ ≤ 1`, and `B` commutes with `b` and with its adjoint. `stir` bounds the change of `Happens.course` over the whole dial (`calm`). The mean of its square is at most `K ^ 2 ‖B‖ ^ 2 / (D - 1)`, where `K` is the number of moments. -/
theorem mean_stir (h : Fair ν) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (K : ℕ) :
    ∫ x, stir b B (state u x) K ^ 2 ∂ν ≤ K ^ 2 * ‖B‖ ^ 2 / (Fintype.card ι - 1) :=
  (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (toss_integrable h hu b B K) (Filter.Eventually.of_forall fun x => stir_sq b B (state u x) K)).trans (toss_mean h two hu steps small com com' K)

/-- **In nearly all states that never change, nothing happens to a given thing.** The assumptions are those of `mean_stir`. Take any `η > 0`. The share of the states in which `B` shows, at some time `z` on the dial, something that differs by `η` or more from what it shows in the unchanging state, is at most `K ^ 2 ‖B‖ ^ 2 / ((D - 1) η ^ 2)`. What `B` shows at the time `z` is `Happens.course`. -/
theorem nearly_all (h : Fair ν) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (hK : K ≠ 0) {η : ℝ} (η0 : 0 < η) :
    ν.real {x | ∃ z : ℂ, ‖z‖ = 1 ∧ η ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} ≤ K ^ 2 * ‖B‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) := by
  have sub : {x | ∃ z : ℂ, ‖z‖ = 1 ∧ η ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} ⊆ {x | η ^ 2 ≤ toss b B (state u x) K} := fun x ⟨z, hz, hx⟩ =>
    (pow_le_pow_left₀ η0.le (hx.trans (calm b B (state u x) hK hz)) 2).trans (stir_sq b B (state u x) K)
  have m := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x => (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _ : 0 ≤ toss b B (state u x) K)) (toss_integrable h hu b B K) (η ^ 2)
  calc ν.real {x | ∃ z : ℂ, ‖z‖ = 1 ∧ η ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} ≤ ν.real {x | η ^ 2 ≤ toss b B (state u x) K} := measureReal_mono sub
    _ ≤ (∫ x, toss b B (state u x) K ∂ν) / η ^ 2 := by
      rw [le_div_iff₀' (by positivity)]
      exact m
    _ ≤ K ^ 2 * ‖B‖ ^ 2 / (Fintype.card ι - 1) / η ^ 2 := div_le_div_of_nonneg_right (toss_mean h two hu steps small com com' K) (sq_nonneg _)
    _ = K ^ 2 * ‖B‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) := div_div _ _ _

/-- **The same with a given share.** Except for a share of at most `s` of the states, `B` shows at all times on the dial what it shows in the unchanging state, up to `K ‖B‖ / √(s (D - 1))`. -/
theorem except_few (h : Fair ν) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (hK : K ≠ 0) (B0 : B ≠ 0) {s : ℝ} (s0 : 0 < s) :
    ν.real {x | ∃ z : ℂ, ‖z‖ = 1 ∧ K * ‖B‖ / √(s * (Fintype.card ι - 1)) ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} ≤ s := by
  have D2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have b0 : 0 < ‖B‖ := norm_pos_iff.mpr B0
  have r0 : 0 < s * ((Fintype.card ι : ℝ) - 1) := mul_pos s0 (by linarith)
  refine (nearly_all h two hu steps small com com' hK (div_pos (mul_pos k0 b0) (Real.sqrt_pos.mpr r0))).trans_eq ?_
  rw [div_pow, Real.sq_sqrt r0.le]
  have : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  field_simp

end rare

section history
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {b B : V →L[ℂ] V} {Φ : V} {K : ℕ} {z : ℂ} {ε : ℝ}

/-- **The same for the history itself.** Ask the clock for the time `z`. If the hand shows something for `K - 1` steps except with the chance `ε ^ 2`, then what `B` shows at this time differs from what it shows in the unchanging state by at most `stir` and `K ε ‖B‖`. -/
theorem history (small : ∀ v, ‖b v‖ ≤ ‖v‖) (one : ‖Φ‖ = 1) (e0 : 0 ≤ ε) (high : 1 - ε ^ 2 ≤ ‖(b ^ (K - 1)) Φ‖ ^ 2) (apart : B * b = b * B) (hK : K ≠ 0) (hz : ‖z‖ = 1) :
    ‖⟪Within.ask b K z Φ, B (Within.ask b K z Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ stir b B Φ K + K * ε * ‖B‖ := by
  have e : ⟪Within.ask b K z Φ, B (Within.ask b K z Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ = (⟪Within.ask b K z Φ, B (Within.ask b K z Φ)⟫_ℂ - course b B Φ K z) + (course b B Φ K z - ⟪Φ, B Φ⟫_ℂ) := by ring
  rw [e, add_comm (stir b B Φ K)]
  exact (norm_add_le _ _).trans (add_le_add (happens small one e0 high apart hK hz) (calm b B Φ hK hz))

end history

section haar
open Evenhanded
variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- A universe that consists of the amplitudes alone, with a law that does nothing. Every unitary map of the amplitudes commutes with this law. -/
abbrev still : ℝ → EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι := fun _ => LinearIsometry.id

/-- **The average over all states that prefers none.** Take one list of amplitudes `ψ` and apply all unitary maps to it, each with the same weight. This weight is the measure of Haar on the group of all unitary maps (`Evenhanded.even`). -/
noncomputable def haar (ψ : EuclideanSpace ℂ ι) : Measure (ι → ℂ) := (even (still ι)).map fun g i => act (still ι) g ψ i

variable {ι}

omit [DecidableEq ι] in
theorem orbit_continuous (ψ : EuclideanSpace ℂ ι) : Continuous fun (g : changes (still ι)) (i : ι) => act (still ι) g ψ i :=
  continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) ψ).continuous.comp (continuous_subtype_val.comp continuous_subtype_val))

instance (ψ : EuclideanSpace ℂ ι) : IsProbabilityMeasure (haar ι ψ) := Measure.isProbabilityMeasure_map (orbit_continuous ψ).aemeasurable

omit [DecidableEq ι] in
/-- **This average prefers no state.** A unitary map of the amplitudes does not change it. Here `T` is the map `W`, written for lists of amplitudes. -/
theorem haar_moved (ψ : EuclideanSpace ℂ ι) (W : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) {T : (ι → ℂ) → ι → ℂ} (hT : Measurable T) (same : ∀ v : EuclideanSpace ℂ ι, (T fun k => v k) = fun i => W v i) : (haar ι ψ).map T = haar ι ψ := by
  obtain ⟨w, hw⟩ := all (still ι) W fun _ _ => rfl
  have mo := (orbit_continuous ψ).measurable
  have e : (T ∘ fun (g : changes (still ι)) (i : ι) => act (still ι) g ψ i) = (fun (g : changes (still ι)) (i : ι) => act (still ι) g ψ i) ∘ fun g => w * g := by
    funext g
    rw [Function.comp_apply, Function.comp_apply, map_mul, hw]
    exact same _
  rw [haar, Measure.map_map hT mo, e, ← Measure.map_map mo (measurable_const_mul w), map_mul_left_eq_self]

omit [DecidableEq ι] in
/-- **It does not matter from which state one starts.** -/
theorem haar_same {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) : haar ι ψ = haar ι φ := by
  obtain ⟨w, hw⟩ := all (still ι) (Retold.carry ψ φ hψ hφ) fun _ _ => rfl
  have t : act (still ι) w ψ = φ := by
    rw [hw]
    exact Retold.step_takes hψ hφ
  haveI : IsProbabilityMeasure (Measure.map (· * w) (even (still ι))) := Measure.isProbabilityMeasure_map (measurable_mul_const w).aemeasurable
  have r : Measure.map (· * w) (even (still ι)) = even (still ι) := only_even (still ι) _
  have mo := (orbit_continuous ψ).measurable
  have e : (fun (g : changes (still ι)) (i : ι) => act (still ι) g φ i) = (fun (g : changes (still ι)) (i : ι) => act (still ι) g ψ i) ∘ fun g => g * w := by
    funext g
    rw [Function.comp_apply, map_mul, ← t]
    rfl
  rw [haar, haar, e, ← Measure.map_map mo (measurable_mul_const w), r]

/-- A quarter turn of a single number. -/
noncomputable def spin : ℂ ≃ₗᵢ[ℂ] ℂ := ⟨LinearEquiv.smulOfUnit (Units.mk0 Complex.I Complex.I_ne_zero), fun x => by
  show ‖Complex.I * x‖ = ‖x‖
  rw [norm_mul, Complex.norm_I, one_mul]⟩

/-- **The average over all states is an even choice.** So everything that is proved for `Fair` holds for it. -/
theorem haar_fair {ψ : EuclideanSpace ℂ ι} (one : ‖ψ‖ = 1) : Fair (haar ι ψ) where
  unit := by
    refine (ae_map_iff (orbit_continuous ψ).aemeasurable (isClosed_eq (continuous_finset_sum _ fun i _ => (continuous_apply i).norm.pow 2) continuous_const).measurableSet).mpr (Filter.Eventually.of_forall fun g => ?_)
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, one, one_pow]
  turn i := haar_moved ψ (LinearIsometryEquiv.piLpCongrRight 2 fun k => if k = i then spin else LinearIsometryEquiv.refl ℂ ℂ) (quarter_continuous i).measurable fun v => by
    funext k
    rw [quarter_at, LinearIsometryEquiv.piLpCongrRight_apply]
    show _ = (if k = i then spin else LinearIsometryEquiv.refl ℂ ℂ) (v k)
    by_cases hk : k = i
    · rw [if_pos hk, if_pos hk]
      rfl
    · rw [if_neg hk, if_neg hk]
      rfl
  swap i j := haar_moved ψ (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap i j)) (exchange_continuous _).measurable fun v => by
    funext k
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    rfl

end haar

section all
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} [Fintype ι] [DecidableEq ι] {b B : V →L[ℂ] V} {u : ι → V} {K : ℕ}

/-- **Clocks are common, events are rare.** `u` is a list of `D ≥ 2` states at right angles, for example a basis of the states with one energy. Each state of the list has a definite number of steps of the hand `b` (`Counted`), `‖b‖ ≤ 1`, and `B` commutes with `b` and with its adjoint. Average over all states `∑ i, x i • u i` of length one, with the average that prefers none (`haar`). Take any `η > 0`. The share of the states in which `B` shows, at some time on the dial of `K` moments, something that differs by `η` or more from what it shows in the unchanging state, is at most `K ^ 2 ‖B‖ ^ 2 / ((D - 1) η ^ 2)`. -/
theorem uneventful {ψ : EuclideanSpace ℂ ι} (one : ‖ψ‖ = 1) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (hK : K ≠ 0) {η : ℝ} (η0 : 0 < η) :
    (haar ι ψ).real {x | ∃ z : ℂ, ‖z‖ = 1 ∧ η ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} ≤ K ^ 2 * ‖B‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) :=
  nearly_all (haar_fair one) two hu steps small com com' hK η0

end all

section wave
open Stored Waveclocks
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem hand_pow_at (k : κ) (m : ℕ) (f : Field κ W) (n : κ →₀ ℕ) : (hand k ^ m) f n = f (n + Finsupp.single k m) := by
  induction m generalizing f with
  | zero => rw [pow_zero, Finsupp.single_zero, add_zero]; rfl
  | succ m ih => rw [pow_succ, ContinuousLinearMap.mul_apply, ih, hand_at, add_assoc, ← Finsupp.single_add]

/-- **In a field, a state with one pattern of quanta has a definite number of steps of the hand of each wave.** The number is the number of quanta in this wave. The rest of the universe may be in any state `w`. -/
theorem counted (k : κ) (n : κ →₀ ℕ) (w : W) : Counted (hand k) (only n w : Field κ W) := by
  classical
  have le : Finsupp.single k (n k) ≤ n := fun j => by
    by_cases h : k = j
    · subst h
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      exact Nat.zero_le _
  refine ⟨n k, only (n - Finsupp.single k (n k)) w, ?_, ?_⟩
  · rw [adjoint_pow]
    refine (ext_inner_right ℂ fun f => ?_).symm
    rw [adjoint_inner_left, only_inner, only_inner, hand_pow_at, tsub_add_cancel_of_le le]
  · refine same fun m => ?_
    rw [hand_pow_at, only_at, if_neg fun e => ?_]
    · exact (Measure.ae_count_iff.mp (Lp.coeFn_zero W 2 (Measure.count : Measure (κ →₀ ℕ))) m).symm
    · have := DFunLike.congr_fun e k
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
      omega

omit [Countable κ] [CompleteSpace W] in
theorem only_smul (n : κ →₀ ℕ) (c : ℂ) (w : W) : (only n (c • w) : Field κ W) = c • only n w := by
  classical
  refine same fun m => ?_
  rw [at_smul, only_at, only_at]
  split_ifs
  · rfl
  · rw [smul_zero]

omit [CompleteSpace W] in
/-- The law turns a state with one pattern of quanta with the energy of the pattern, and moves the rest by its own law. -/
theorem law_only (ω : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (t : ℝ) (n : κ →₀ ℕ) (w : W) : law ω R t (only n w) = OneTime.turn (-energy ω n * t) • only n (R t w) := by
  classical
  refine same fun m => ?_
  rw [law, swing_at, at_smul, only_at, only_at]
  split_ifs with h
  · rw [h]
  · rw [map_zero, smul_zero, smul_zero]

end wave

section swing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {b B : V →L[ℂ] V} {Φ : V} {K : ℕ} {z c : ℂ}

/-- What a thing shows in the course of time, if the state connects it with one step of the hand only, by the number `c` in both directions, and two steps of the hand give nothing. -/
theorem course_step (t0 : ⟪Φ, B Φ⟫_ℂ = 0) (t1 : ⟪Φ, B (b Φ)⟫_ℂ = c) (t1' : ⟪b Φ, B Φ⟫_ℂ = c) (t2 : (b ^ 2) Φ = 0) (hK : K ≠ 0) (hz : ‖z‖ = 1) : course b B Φ K z = (K - 1 : ℂ) / K * (c * (z + conj z)) := by
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have k1 : ∀ l : ℕ, z ^ l * conj z ^ (l + 1) = conj z := fun l => by rw [pow_succ (conj z), ← mul_assoc, ← mul_pow, zz, one_pow, one_mul]
  have k2 : ∀ l : ℕ, z ^ (l + 1) * conj z ^ l = z := fun l => by rw [pow_succ z, mul_right_comm, ← mul_pow, zz, one_pow, one_mul]
  have high : ∀ d : ℕ, 2 ≤ d → (b ^ d) Φ = 0 := fun d hd => by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [add_comm, pow_add, ContinuousLinearMap.mul_apply, t2, map_zero]
  have T : ∀ l m : ℕ, tie b B Φ l m = (if m = l + 1 then c else 0) + (if l = m + 1 then c else 0) := fun l m => by
    rcases lt_trichotomy l m with h | h | h
    · rw [tie, if_pos h.le, if_neg (show ¬l = m + 1 by omega), add_zero]
      by_cases e : m = l + 1
      · rw [if_pos e, e, Nat.add_sub_cancel_left, pow_one, t1]
      · rw [if_neg e, high (m - l) (by omega), map_zero, inner_zero_right]
    · rw [h, tie, if_pos le_rfl, Nat.sub_self, pow_zero, ContinuousLinearMap.one_apply, t0, if_neg (show ¬m = m + 1 by omega), add_zero]
    · rw [tie, if_neg (show ¬l ≤ m by omega), if_neg (show ¬m = l + 1 by omega), zero_add]
      by_cases e : l = m + 1
      · rw [if_pos e, e, Nat.add_sub_cancel_left, pow_one, t1']
      · rw [if_neg e, high (l - m) (by omega), inner_zero_left]
  have first : ∀ l ∈ Finset.range K, ∑ m ∈ Finset.range K, (if m = l + 1 then z ^ l * conj z ^ m * c else 0) = if l + 1 < K then c * conj z else 0 := fun l _ => by
    simp only [Finset.sum_ite_eq', Finset.mem_range]
    refine if_congr Iff.rfl ?_ rfl
    rw [k1, mul_comm]
  have second : ∀ l ∈ Finset.range K, ∑ m ∈ Finset.range K, (if l = m + 1 then z ^ l * conj z ^ m * c else 0) = if 1 ≤ l then c * z else 0 := fun l hl => by
    rcases l with _ | l'
    · rw [if_neg (show ¬1 ≤ 0 by omega)]
      exact Finset.sum_eq_zero fun m _ => if_neg (by omega)
    · have lt : l' < K := by have := Finset.mem_range.mp hl; omega
      simp only [add_left_inj, Finset.sum_ite_eq, Finset.mem_range]
      rw [if_pos lt, if_pos (show 1 ≤ l' + 1 by omega), k2, mul_comm]
  have rows : ∑ l ∈ Finset.range K, ∑ m ∈ Finset.range K, z ^ l * conj z ^ m * tie b B Φ l m = ∑ l ∈ Finset.range K, ((if l + 1 < K then c * conj z else 0) + if 1 ≤ l then c * z else 0) := Finset.sum_congr rfl fun l hl => by
    rw [← first l hl, ← second l hl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [T]
    split_ifs <;> ring
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have A1 : ∑ l ∈ Finset.range (n + 1), (if l + 1 < n + 1 then c * conj z else 0) = n * (c * conj z) := by
    have e1 : ∀ l ∈ Finset.range n, (if l + 1 < n + 1 then c * conj z else 0) = c * conj z := fun l hl => if_pos (Nat.succ_lt_succ (Finset.mem_range.mp hl))
    rw [Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero, Finset.sum_congr rfl e1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have A2 : ∑ l ∈ Finset.range (n + 1), (if 1 ≤ l then c * z else 0) = n * (c * z) := by
    have e2 : ∀ l ∈ Finset.range n, (if 1 ≤ l + 1 then c * z else 0) = c * z := fun l _ => if_pos (Nat.le_add_left 1 l)
    rw [Finset.sum_range_succ', if_neg (show ¬1 ≤ 0 by omega), add_zero, Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [course, rows, Finset.sum_add_distrib, A1, A2]
  have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp
  ring

end swing

section atom
open Stored Waveclocks
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The two states of a field and a thing with two states `e₀` and `e₁` that have the energy of one quantum of the wave `k`, if the upper state `e₁` of the thing has this energy: one quantum and the thing below, no quantum and the thing above. -/
noncomputable def duo (k : κ) (e₀ e₁ : W) : Fin 2 → Field κ W := ![only (Finsupp.single k 1) e₀, only 0 e₁]

/-- The equal sum of the two states `duo`. -/
noncomputable def blend (k : κ) (e₀ e₁ : W) : Field κ W := state (duo k e₀ e₁) fun _ => ((√2 : ℝ) : ℂ)⁻¹

/-- **With two states of one energy, something happens.** The universe is a field and a thing with two states `e₀` and `e₁` of length one, at right angles, for example an atom. The law of the thing leaves `e₀` alone and turns `e₁` as the law of the field turns one quantum of the wave `k`, so that the two states `duo` of the universe have the same energy. The hand is the wave `k`. The thing `σ` exchanges `e₀` and `e₁`. Then all conditions of `uneventful` hold with two states: the two states are of length one and at right angles, each has a definite number of steps of the hand, the hand does not lengthen, and `σ` commutes with the hand and with its adjoint. The equal sum `blend` of the two states has length one and the law only turns it. But in the course of time on a dial with `K` places, `σ` shows `(K - 1) / K` times the real part of the time `z`: it goes from `(K - 1) / K` to `-(K - 1) / K` and back. -/
theorem swings (k : κ) {ω : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {e₀ e₁ : W} (n0 : ‖e₀‖ = 1) (n1 : ‖e₁‖ = 1) (perp : ⟪e₀, e₁⟫_ℂ = 0) {σ : W →L[ℂ] W} (s0 : σ e₀ = e₁) (s1 : σ e₁ = e₀) (r0 : ∀ t, R t e₀ = e₀) (r1 : ∀ t, R t e₁ = OneTime.turn (-ω k * t) • e₁) : Orthonormal ℂ (duo k e₀ e₁) ∧ (∀ i, Counted (hand k) (duo k e₀ e₁ i)) ∧ ‖hand (W := W) k‖ ≤ 1 ∧ beside σ * hand k = hand k * beside σ ∧ beside σ * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * beside σ ∧ ‖blend k e₀ e₁‖ = 1 ∧ (∀ t, law ω R t (blend k e₀ e₁) = OneTime.turn (-ω k * t) • blend k e₀ e₁) ∧ ∀ (K : ℕ) (z : ℂ), K ≠ 0 → ‖z‖ = 1 → course (hand k) (beside σ) (blend k e₀ e₁) K z = (K - 1 : ℂ) / K * z.re := by
  classical
  have Q0 : Finsupp.single k 1 ≠ (0 : κ →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  have h0 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, n0]; simp
  have h1 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, n1]; simp
  have i00 : ⟪(only (Finsupp.single k 1) e₀ : Field κ W), only (Finsupp.single k 1) e₀⟫_ℂ = 1 := by rw [only_inner, only_at, if_pos rfl, h0]
  have i01 : ⟪(only (Finsupp.single k 1) e₀ : Field κ W), only 0 e₁⟫_ℂ = 0 := by rw [only_inner, only_at, if_neg Q0, inner_zero_right]
  have i10 : ⟪(only 0 e₁ : Field κ W), only (Finsupp.single k 1) e₀⟫_ℂ = 0 := by rw [only_inner, only_at, if_neg Q0.symm, inner_zero_right]
  have i11 : ⟪(only 0 e₁ : Field κ W), only 0 e₁⟫_ℂ = 1 := by rw [only_inner, only_at, if_pos rfl, h1]
  have hu : Orthonormal ℂ (duo k e₀ e₁) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact i00
    · exact i01
    · exact i10
    · exact i11
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((√2 : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  have cc : conj c * c = 1 / 2 := by
    rw [hc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have cn : ‖c‖ ^ 2 = 1 / 2 := by
    rw [hc, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have Φs : blend k e₀ e₁ = state (duo k e₀ e₁) fun _ => c := by rw [hc]; rfl
  have Φe : blend k e₀ e₁ = c • only (Finsupp.single k 1) e₀ + c • only 0 e₁ := Φs.trans (by rw [state, Fin.sum_univ_two]; rfl)
  set Φ : Field κ W := blend k e₀ e₁ with hΦ
  have pt : ∀ m : κ →₀ ℕ, Φ m = (if m = Finsupp.single k 1 then c • e₀ else 0) + (if m = 0 then c • e₁ else 0) := fun m => by
    rw [Φe, at_add, at_smul, at_smul, only_at, only_at, smul_ite, smul_ite, smul_zero]
  have two : ∀ m : κ →₀ ℕ, m + Finsupp.single k 2 ≠ Finsupp.single k 1 ∧ m + Finsupp.single k 2 ≠ 0 := fun m => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := DFunLike.congr_fun e k
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same] at this
      omega
    · have := DFunLike.congr_fun e k
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at this
      omega
  have t2 : (hand k ^ 2) Φ = 0 := same fun m => by
    rw [hand_pow_at, pt, if_neg (two m).1, if_neg (two m).2, add_zero]
    exact (Measure.ae_count_iff.mp (Lp.coeFn_zero W 2 (Measure.count : Measure (κ →₀ ℕ))) m).symm
  have left : ∀ f : Field κ W, ⟪Φ, f⟫_ℂ = conj c * ⟪e₀, f (Finsupp.single k 1)⟫_ℂ + conj c * ⟪e₁, f 0⟫_ℂ := fun f => by
    rw [Φe, inner_add_left, inner_smul_left, inner_smul_left, only_inner, only_inner]
  have BΦ : ∀ m : κ →₀ ℕ, beside σ Φ m = (if m = Finsupp.single k 1 then c • e₁ else 0) + (if m = 0 then c • e₀ else 0) := fun m => by
    rw [beside_at, pt, map_add]
    split_ifs <;> simp [s0, s1]
  have bΦ : hand k Φ = c • only 0 e₀ := same fun m => by
    have z : m + Finsupp.single k 1 ≠ 0 := fun e => by
      have := DFunLike.congr_fun e k
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at this
      omega
    rw [hand_at, pt, at_smul, only_at, if_neg z, add_zero]
    by_cases h : m = 0
    · rw [if_pos h, if_pos (show m + Finsupp.single k 1 = Finsupp.single k 1 by rw [h, zero_add])]
    · rw [if_neg h, if_neg (fun e => h (add_right_cancel (e.trans (zero_add _).symm)) : ¬m + Finsupp.single k 1 = Finsupp.single k 1), smul_zero]
  have t0 : ⟪Φ, beside σ Φ⟫_ℂ = 0 := by
    rw [left, BΦ, BΦ, if_pos rfl, if_neg Q0, if_neg Q0.symm, if_pos rfl, add_zero, zero_add, inner_smul_right, inner_smul_right, perp, inner_eq_zero_symm.mp perp, mul_zero, mul_zero, add_zero]
  have t1 : ⟪Φ, beside σ (hand k Φ)⟫_ℂ = 1 / 2 := by
    rw [left, bΦ, beside_at, beside_at, at_smul, at_smul, only_at, only_at, if_neg Q0, if_pos rfl, smul_zero, map_zero, inner_zero_right, mul_zero, zero_add, map_smul, s0, inner_smul_right, h1, ← mul_assoc, cc, mul_one]
  have t1' : ⟪hand k Φ, beside σ Φ⟫_ℂ = 1 / 2 := by
    rw [bΦ, inner_smul_left, only_inner, BΦ, if_neg Q0.symm, if_pos rfl, zero_add, inner_smul_right, h0, ← mul_assoc, cc, mul_one]
  refine ⟨hu, fun i => ?_, swap_small _ _, (beside_swap σ 0 (Finsupp.single k 1)).eq, ?_, ?_, fun t => ?_, fun K z hK hz => ?_⟩
  · fin_cases i <;> exact counted k _ _
  · have := (beside_swap σ (Finsupp.single k 1) 0).eq
    rw [← swap_star 0 (Finsupp.single k 1)] at this
    exact this
  · have := state_norm hu fun _ => c
    rw [Fin.sum_univ_two, cn, ← Φs] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (this.trans (by norm_num))
  · rw [Φs]
    refine state_rest (fun i => ?_) _
    fin_cases i
    · show law ω R t (only (Finsupp.single k 1) e₀) = OneTime.turn (-ω k * t) • only (Finsupp.single k 1) e₀
      rw [law_only, r0, energy_one, Nat.cast_one, one_mul]
    · show law ω R t (only 0 e₁) = OneTime.turn (-ω k * t) • only 0 e₁
      have e0 : energy ω 0 = 0 := Finsupp.sum_zero_index
      have o : OneTime.turn (-0 * t) = 1 := by simp [OneTime.turn]
      rw [law_only, r1, only_smul, e0, o, one_smul]
  · rw [course_step t0 t1 t1' t2 hK hz, Complex.add_conj]
    push_cast
    ring

end atom

section two
open Stored Waveclocks OneTime
variable {κ : Type*} [Countable κ]

/-- A thing with two states: two amplitudes. -/
abbrev Atom := Store (Fin 2) ℂ

/-- The lower state of the thing. -/
noncomputable def low : Atom := only 0 1

/-- The upper state of the thing. -/
noncomputable def high : Atom := only 1 1

/-- The thing that exchanges the two states. -/
noncomputable def flip : Atom →L[ℂ] Atom := lower (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)

/-- The law of the thing, if the upper state has the energy `E`: it turns the upper state and leaves the lower state alone. -/
noncomputable def own (E : ℝ) (t : ℝ) : Atom ≃ₗᵢ[ℂ] Atom := swing (fun i : Fin 2 => if i = 1 then turn (-E * t) else 1) (fun i => by
  dsimp only
  split_ifs
  · exact turn_norm _
  · exact norm_one) (LinearIsometryEquiv.refl ℂ ℂ)

theorem only_norm {X : Type*} [Countable X] [MeasurableSpace X] [DiscreteMeasurableSpace X] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (x : X) (w : W) : ‖(only x w : Store X W)‖ = ‖w‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), only_inner, only_at, if_pos rfl, ← norm_sq_eq_re_inner]

/-- **There is a universe with an unchanging state in which something happens.** The universe is a field with a wave `k` of any frequency, and a thing with two states whose upper state has the energy of one quantum of this wave. There are no further assumptions. Two states of this universe have the energy of one quantum: one quantum and the thing below, no quantum and the thing above. All conditions of `uneventful` hold for these two states, the wave as the hand and the thing `flip` that exchanges the two states of the thing. The equal sum `blend` of the two states has length one and the law only turns it. In the course of time on a dial with `K` places, `flip` shows `(K - 1) / K` times the real part of the time `z`. So with two states of one energy the bound of `uneventful` must fail, and it does: it is then `K ^ 2 ‖B‖ ^ 2 / η ^ 2`. -/
theorem atom_swings (k : κ) (ω : κ → ℝ) : Orthonormal ℂ (duo k low high) ∧ (∀ i, Counted (hand k) (duo k low high i)) ∧ ‖hand (W := Atom) k‖ ≤ 1 ∧ beside flip * hand k = hand k * beside flip ∧ beside flip * adjoint (hand (W := Atom) k) = adjoint (hand (W := Atom) k) * beside flip ∧ ‖blend k low high‖ = 1 ∧ (∀ t, law ω (own (ω k)) t (blend k low high) = turn (-ω k * t) • blend k low high) ∧ ∀ (K : ℕ) (z : ℂ), K ≠ 0 → ‖z‖ = 1 → course (hand k) (beside flip) (blend k low high) K z = (K - 1 : ℂ) / K * z.re := by
  refine swings k ((only_norm _ _).trans norm_one) ((only_norm _ _).trans norm_one) ?_ ?_ ?_ (fun t => same fun i => ?_) fun t => same fun i => ?_
  · rw [only_inner, only_at, if_neg (by decide), inner_zero_right]
  · have := lower_only (W := ℂ) (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 1 1
    rwa [Equiv.swap_apply_right] at this
  · have := lower_only (W := ℂ) (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 0 1
    rwa [Equiv.swap_apply_left] at this
  · rw [own, swing_at, only_at]
    fin_cases i <;> simp
  · rw [own, swing_at, at_smul, only_at]
    fin_cases i <;> simp

end two

#print axioms quarter_at
#print axioms quarter_continuous
#print axioms exchange_continuous
#print axioms short
#print axioms four_continuous
#print axioms Fair.turned
#print axioms Fair.permuted
#print axioms four_integrable
#print axioms Fair.apart
#print axioms two_integrable
#print axioms Fair.alike
#print axioms Fair.few
#print axioms state_continuous
#print axioms state_norm
#print axioms state_rest
#print axioms form
#print axioms form_integrable
#print axioms mean_form
#print axioms mean_exact
#print axioms seldom
#print axioms adjoint_pow
#print axioms Counted.forth
#print axioms Counted.back
#print axioms tie_link
#print axioms link_small
#print axioms link_none
#print axioms stir_nonneg
#print axioms calm
#print axioms sum_sq_le
#print axioms stir_sq
#print axioms unconnected
#print axioms untied
#print axioms toss_integrable
#print axioms toss_mean
#print axioms mean_stir
#print axioms nearly_all
#print axioms except_few
#print axioms history
#print axioms orbit_continuous
#print axioms haar_moved
#print axioms haar_same
#print axioms haar_fair
#print axioms uneventful
#print axioms hand_pow_at
#print axioms counted
#print axioms only_smul
#print axioms law_only
#print axioms course_step
#print axioms swings
#print axioms only_norm
#print axioms atom_swings
end Uneventful
