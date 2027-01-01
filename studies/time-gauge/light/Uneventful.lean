import Happens
import Evenhanded
import Waveclocks
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/- **In nearly every state that never changes, nothing happens.** Take all states with one energy. They are the states `∑ i, x i • u i` with amplitudes `x`, for a list `u` of states of this energy at right angles. Choose the amplitudes evenly. Then a thing that is not the clock is connected with the steps of the hand only by about `1 / √D`, where `D` is the number of states in the list. So in the history that the clock makes, the thing shows the same at all times, up to about `K / √D` for all moments at once and about `√(K / D)` at one given moment. With two states of one energy this fails: there is an unchanging state in which a thing swings (`atom_swings`). -/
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

section moment
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℂ)} [IsProbabilityMeasure ν] {b B : V →L[ℂ] V} {u : ι → V} {K : ℕ} {z : ℂ}

theorem pow_full (full : b * adjoint b = 1) (d : ℕ) : b ^ d * adjoint b ^ d = 1 := by
  induction d with
  | zero => rw [pow_zero, pow_zero, mul_one]
  | succ d ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc b, full, one_mul, ih]

/-- **States with different numbers of steps are connected only through the right number of steps of the hand.** `v` has `n` steps and `v'` has `n'` steps. The hand can always be set back (`b * adjoint b = 1`), and `B` commutes with the hand and with its adjoint. Then `⟪v, B b^d v'⟫ = 0` unless `n' = n + d`. -/
theorem Counted.across (full : b * adjoint b = 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) {v v' w w' : V} {n n' : ℕ} (e : v = (adjoint b ^ n) w) (o : (b ^ (n + 1)) v = 0) (e' : v' = (adjoint b ^ n') w') (o' : (b ^ (n' + 1)) v' = 0) {d : ℕ} (ne : n' ≠ n + d) : ⟪v, B ((b ^ d) v')⟫_ℂ = 0 := by
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have q : b ^ n * (B * b ^ d) = B * (b ^ (n + d - (n' + 1)) * b ^ (n' + 1)) := by
      rw [← mul_assoc, ← ((show Commute B b from com).pow_right n).eq, mul_assoc, ← pow_add, ← pow_add]
      congr 2
      omega
    calc ⟪v, B ((b ^ d) v')⟫_ℂ = ⟪adjoint (b ^ n) w, B ((b ^ d) v')⟫_ℂ := by rw [← adjoint_pow, ← e]
      _ = ⟪w, (b ^ n * (B * b ^ d)) v'⟫_ℂ := adjoint_inner_left _ _ _
      _ = ⟪w, B ((b ^ (n + d - (n' + 1))) ((b ^ (n' + 1)) v'))⟫_ℂ := by rw [q]; rfl
      _ = 0 := by rw [o', map_zero, map_zero, inner_zero_right]
  · obtain ⟨r, rfl⟩ : ∃ r, n' = d + r := ⟨n' - d, by omega⟩
    have s : b ^ d * adjoint b ^ (d + r) = adjoint b ^ r := by rw [pow_add, ← mul_assoc, pow_full full, one_mul]
    have bv : (b ^ d) v' = (adjoint b ^ r) w' := by rw [e', ← ContinuousLinearMap.mul_apply, s]
    have c : B ((adjoint b ^ r) w') = (adjoint b ^ r) (B w') := congrArg (fun T : V →L[ℂ] V => T w') ((show Commute B (adjoint b) from com').pow_right r).eq
    have p : b ^ r = b ^ (r - (n + 1)) * b ^ (n + 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc ⟪v, B ((b ^ d) v')⟫_ℂ = ⟪v, adjoint (b ^ r) (B w')⟫_ℂ := by rw [bv, c, adjoint_pow]
      _ = ⟪(b ^ r) v, B w'⟫_ℂ := adjoint_inner_right _ _ _
      _ = ⟪(b ^ (r - (n + 1))) ((b ^ (n + 1)) v), B w'⟫_ℂ := by rw [p]; rfl
      _ = 0 := by rw [o, map_zero, inner_zero_left]

/-- The same for steps back: `⟪b^d v', B v⟫ = 0` unless `n' = n + d`. -/
theorem Counted.across' (full : b * adjoint b = 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) {v v' w w' : V} {n n' : ℕ} (e : v = (adjoint b ^ n) w) (o : (b ^ (n + 1)) v = 0) (e' : v' = (adjoint b ^ n') w') (o' : (b ^ (n' + 1)) v' = 0) {d : ℕ} (ne : n' ≠ n + d) : ⟪(b ^ d) v', B v⟫_ℂ = 0 := by
  have a1 : adjoint B * b = b * adjoint B := by
    have := congrArg star com'
    simp only [star_mul, ContinuousLinearMap.star_eq_adjoint, adjoint_adjoint] at this
    exact this.symm
  have a2 : adjoint B * adjoint b = adjoint b * adjoint B := by
    have := congrArg star com
    simp only [star_mul, ContinuousLinearMap.star_eq_adjoint] at this
    exact this.symm
  rw [← inner_conj_symm, ← adjoint_inner_right B v ((b ^ d) v'), Counted.across full a1 a2 e o e' o' ne, map_zero]

/-- The connection `link` between a state with `n` steps and a state with `n'` steps is zero unless `n' + l = n + m`. -/
theorem link_apart (full : b * adjoint b = 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) {v v' w w' : V} {n n' : ℕ} (e : v = (adjoint b ^ n) w) (o : (b ^ (n + 1)) v = 0) (e' : v' = (adjoint b ^ n') w') (o' : (b ^ (n' + 1)) v' = 0) {l m : ℕ} (ne : n' + l ≠ n + m) : ⟪v, link b B l m v'⟫_ℂ = 0 := by
  unfold link
  split_ifs with h
  · exact Counted.across full com com' e o e' o' (by omega)
  · rw [ContinuousLinearMap.mul_apply, adjoint_inner_right]
    exact Counted.across' full com com' e' o' e o (by omega)

/-- The operator whose mean in a state is the difference between what `B` shows at the moment `z` and what it shows in the unchanging state. -/
noncomputable def drift (b B : V →L[ℂ] V) (K : ℕ) (z : ℂ) : V →L[ℂ] V := (K : ℂ)⁻¹ • ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, (z ^ l * conj z ^ m) • link b B l m

theorem drift_inner (b B : V →L[ℂ] V) (K : ℕ) (z : ℂ) (x y : V) : ⟪x, drift b B K z y⟫_ℂ = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, z ^ l * conj z ^ m * ⟪x, link b B l m y⟫_ℂ := by
  simp only [drift, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, inner_smul_right, inner_sum]

theorem course_drift (b B : V →L[ℂ] V) (Φ : V) (hK : K ≠ 0) (hz : ‖z‖ = 1) : course b B Φ K z - ⟪Φ, B Φ⟫_ℂ = ⟪Φ, drift b B K z Φ⟫_ℂ := by
  have k0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have split : ∀ l ∈ Finset.range K, ∑ m ∈ Finset.range K, z ^ l * conj z ^ m * tie b B Φ l m = ⟪Φ, B Φ⟫_ℂ + ∑ m ∈ (Finset.range K).erase l, z ^ l * conj z ^ m * tie b B Φ l m := fun l hl => by
    rw [← Finset.add_sum_erase _ _ hl, ← mul_pow, zz, one_pow, one_mul, tie, if_pos le_rfl, Nat.sub_self, pow_zero, ContinuousLinearMap.one_apply]
  rw [drift_inner, course, Finset.sum_congr rfl split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ k0, add_sub_cancel_left]
  simp only [tie_link]

theorem lone_sq {α : Type*} (s : Finset α) (f : α → ℂ) (lone : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) : ‖∑ i ∈ s, f i‖ ^ 2 ≤ ∑ i ∈ s, ‖f i‖ ^ 2 := by
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i, hi, fi⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j hj ji => by_contra fun fj => ji (lone j hj i hi fj fi)]
    exact Finset.single_le_sum (f := fun i => ‖f i‖ ^ 2) (fun _ _ => sq_nonneg _) hi
  · push_neg at h
    rw [Finset.sum_eq_zero h, norm_zero, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaled_sq (hK : K ≠ 0) (Y : ℕ → ℂ) : ‖(K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, Y l‖ ^ 2 ≤ (K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, ‖Y l‖ ^ 2 := by
  have kne : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have s := sum_sq_le (Finset.range K) fun l => ‖Y l‖
  rw [Finset.card_range] at s
  have s1 : ‖∑ l ∈ Finset.range K, Y l‖ ^ 2 ≤ K * ∑ l ∈ Finset.range K, ‖Y l‖ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans s
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  calc ((K : ℝ)⁻¹) ^ 2 * ‖∑ l ∈ Finset.range K, Y l‖ ^ 2 ≤ ((K : ℝ)⁻¹) ^ 2 * (K * ∑ l ∈ Finset.range K, ‖Y l‖ ^ 2) := mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    _ = (K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, ‖Y l‖ ^ 2 := by rw [sq, mul_assoc, inv_mul_cancel_left₀ kne]

/-- Between two states with definite numbers of steps, each row of `drift` has at most one connection that is not zero. So the squares add. -/
theorem drift_entry (full : b * adjoint b = 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) {v v' w w' : V} {n n' : ℕ} (e : v = (adjoint b ^ n) w) (o : (b ^ (n + 1)) v = 0) (e' : v' = (adjoint b ^ n') w') (o' : (b ^ (n' + 1)) v' = 0) (hK : K ≠ 0) (hz : ‖z‖ = 1) : ‖⟪v, drift b B K z v'⟫_ℂ‖ ^ 2 ≤ (K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, ‖⟪v, link b B l m v'⟫_ℂ‖ ^ 2 := by
  have row : ∀ l ∈ Finset.range K, ‖∑ m ∈ (Finset.range K).erase l, z ^ l * conj z ^ m * ⟪v, link b B l m v'⟫_ℂ‖ ^ 2 ≤ ∑ m ∈ (Finset.range K).erase l, ‖⟪v, link b B l m v'⟫_ℂ‖ ^ 2 := fun l _ => by
    refine (lone_sq _ _ fun i _ j _ fi fj => ?_).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
    · have ei : n' + l = n + i := by_contra fun ne => fi (by rw [link_apart full com com' e o e' o' ne, mul_zero])
      have ej : n' + l = n + j := by_contra fun ne => fj (by rw [link_apart full com com' e o e' o' ne, mul_zero])
      omega
    · rw [norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, hz, one_pow, one_pow, one_mul, one_mul]
  rw [drift_inner]
  exact (scaled_sq hK _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum row) (inv_nonneg.mpr (Nat.cast_nonneg K)))

omit [CompleteSpace V] in
theorem entries_le (hu : Orthonormal ℂ u) (A : V →L[ℂ] V) : ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 ≤ Fintype.card ι * ‖A‖ ^ 2 := by
  calc ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 ≤ ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι), ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩) fun p _ _ => sq_nonneg _
    _ = ∑ j, ∑ i, ‖⟪u i, A (u j)⟫_ℂ‖ ^ 2 := by rw [Finset.sum_product, Finset.sum_comm]
    _ ≤ ∑ _j : ι, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ => (hu.sum_inner_products_le (A (u j))).trans (pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans_eq (by rw [hu.1 j, mul_one])) 2)
    _ = Fintype.card ι * ‖A‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [CompleteSpace V] in
theorem mean_le (h : Fair ν) (two : 2 ≤ Fintype.card ι) (u : ι → V) (A : V →L[ℂ] V) (diag : ∀ i, ⟪u i, A (u i)⟫_ℂ = 0) : ∫ x, ‖⟪state u x, A (state u x)⟫_ℂ‖ ^ 2 ∂ν ≤ (∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, A (u p.2)⟫_ℂ‖ ^ 2) / (Fintype.card ι * (Fintype.card ι - 1)) := by
  have D2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  have m : ∀ p ∈ (Finset.univ : Finset ι).offDiag, ∫ x, ‖x p.1‖ ^ 2 * ‖x p.2‖ ^ 2 ∂ν ≤ 1 / (Fintype.card ι * (Fintype.card ι - 1)) := fun p hp => by
    rw [le_div_iff₀' (by nlinarith)]
    exact h.few (Finset.mem_offDiag.mp hp).2.2
  rw [mean_form h u A diag, div_eq_mul_one_div, Finset.sum_mul]
  exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (m p hp) (sq_nonneg _)

/-- The mean square of `drift` over the states. -/
theorem mean_drift (h : Fair ν) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (full : b * adjoint b = 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (hK : K ≠ 0) (hz : ‖z‖ = 1) : ∫ x, ‖⟪state u x, drift b B K z (state u x)⟫_ℂ‖ ^ 2 ∂ν ≤ (K - 1) * ‖B‖ ^ 2 / (Fintype.card ι - 1) := by
  have D2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  choose N w eN oN using steps
  have diag : ∀ i, ⟪u i, drift b B K z (u i)⟫_ℂ = 0 := fun i => by
    have zero : ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, z ^ l * conj z ^ m * ⟪u i, link b B l m (u i)⟫_ℂ = 0 := Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m hm => by
      rw [link_none ⟨N i, w i, eN i, oN i⟩ com com' (Finset.ne_of_mem_erase hm).symm, mul_zero]
    rw [drift_inner, zero, mul_zero]
  have cnt : ∑ l ∈ Finset.range K, ∑ _m ∈ (Finset.range K).erase l, ((Fintype.card ι : ℝ) * ‖B‖ ^ 2) = K * ((K - 1) * ((Fintype.card ι : ℝ) * ‖B‖ ^ 2)) := by
    rw [Finset.sum_congr rfl fun l hl => show ∑ _m ∈ (Finset.range K).erase l, ((Fintype.card ι : ℝ) * ‖B‖ ^ 2) = ((K - 1 : ℕ) : ℝ) * ((Fintype.card ι : ℝ) * ‖B‖ ^ 2) by rw [Finset.sum_const, Finset.card_erase_of_mem hl, Finset.card_range, nsmul_eq_mul], Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hK), Nat.cast_one]
  have entries : ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, drift b B K z (u p.2)⟫_ℂ‖ ^ 2 ≤ (K - 1) * ((Fintype.card ι : ℝ) * ‖B‖ ^ 2) := by
    calc ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, drift b B K z (u p.2)⟫_ℂ‖ ^ 2
        ≤ ∑ p ∈ (Finset.univ : Finset ι).offDiag, (K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, ‖⟪u p.1, link b B l m (u p.2)⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun p _ => drift_entry full com com' (eN p.1) (oN p.1) (eN p.2) (oN p.2) hK hz
      _ = (K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, ∑ m ∈ (Finset.range K).erase l, ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪u p.1, link b B l m (u p.2)⟫_ℂ‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => Finset.sum_comm)
      _ ≤ (K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, ∑ _m ∈ (Finset.range K).erase l, ((Fintype.card ι : ℝ) * ‖B‖ ^ 2) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => (entries_le hu _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (link_small small B l m) 2) (Nat.cast_nonneg _))) (inv_nonneg.mpr k0.le)
      _ = (K - 1) * ((Fintype.card ι : ℝ) * ‖B‖ ^ 2) := by rw [cnt, inv_mul_cancel_left₀ k0.ne']
  refine (mean_le h two u _ diag).trans ((div_le_div_of_nonneg_right entries (by nlinarith)).trans_eq ?_)
  have d0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have d1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- **At one given moment a thing differs little from what it shows in the unchanging state, on average over the states.** The assumptions are those of `mean_stir`, and the hand can always be set back (`b * adjoint b = 1`, true for a wave). Then states with different numbers of steps are connected only through the right number of steps of the hand, so connections with different numbers of steps do not add up. For one moment `z` the mean of the square of the difference is at most `(K - 1) ‖B‖ ^ 2 / (D - 1)`, in place of `K ^ 2 ‖B‖ ^ 2 / (D - 1)` for all moments at once. -/
theorem mean_moment (h : Fair ν) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (full : b * adjoint b = 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (hK : K ≠ 0) (hz : ‖z‖ = 1) : ∫ x, ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖ ^ 2 ∂ν ≤ (K - 1) * ‖B‖ ^ 2 / (Fintype.card ι - 1) := by
  have key : ∀ x : ι → ℂ, course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ = ⟪state u x, drift b B K z (state u x)⟫_ℂ := fun x => course_drift b B (state u x) hK hz
  simp only [key]
  exact mean_drift h two hu steps small full com com' hK hz

/-- **At one given moment, nothing happens to a given thing in nearly all states.** The assumptions are those of `mean_moment`. Take one moment `z` on the dial and any `η > 0`. The share of the states in which `B` differs at this moment by `η` or more from what it shows in the unchanging state is at most `(K - 1) ‖B‖ ^ 2 / ((D - 1) η ^ 2)`. -/
theorem at_moment (h : Fair ν) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (full : b * adjoint b = 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (hK : K ≠ 0) (hz : ‖z‖ = 1) {η : ℝ} (η0 : 0 < η) : ν.real {x | η ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} ≤ (K - 1) * ‖B‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) := by
  have sub : {x | η ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} ⊆ {x | η ^ 2 ≤ ‖⟪state u x, drift b B K z (state u x)⟫_ℂ‖ ^ 2} := fun x hx => by
    rw [Set.mem_setOf_eq, ← course_drift b B (state u x) hK hz]
    exact pow_le_pow_left₀ η0.le hx 2
  have m := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg ‖⟪state u x, drift b B K z (state u x)⟫_ℂ‖) (form_integrable h hu (drift b B K z)) (η ^ 2)
  calc ν.real {x | η ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} ≤ ν.real {x | η ^ 2 ≤ ‖⟪state u x, drift b B K z (state u x)⟫_ℂ‖ ^ 2} := measureReal_mono sub
    _ ≤ (∫ x, ‖⟪state u x, drift b B K z (state u x)⟫_ℂ‖ ^ 2 ∂ν) / η ^ 2 := by
      rw [le_div_iff₀' (by positivity)]
      exact m
    _ ≤ (K - 1) * ‖B‖ ^ 2 / (Fintype.card ι - 1) / η ^ 2 := div_le_div_of_nonneg_right (mean_drift h two hu steps small full com com' hK hz) (sq_nonneg _)
    _ = (K - 1) * ‖B‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) := div_div _ _ _

end moment

section history
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {b B : V →L[ℂ] V} {Φ : V} {K : ℕ} {z : ℂ} {ε : ℝ}

/-- **The same for the history itself.** Ask the clock for the time `z`. If the hand shows something for `K - 1` steps except with the chance `ε ^ 2`, then what `B` shows at this time differs from what it shows in the unchanging state by at most `stir` and `K ε ‖B‖`. -/
theorem history (small : ∀ v, ‖b v‖ ≤ ‖v‖) (one : ‖Φ‖ = 1) (e0 : 0 ≤ ε) (high : 1 - ε ^ 2 ≤ ‖(b ^ (K - 1)) Φ‖ ^ 2) (apart : B * b = b * B) (hK : K ≠ 0) (hz : ‖z‖ = 1) :
    ‖⟪Within.ask b K z Φ, B (Within.ask b K z Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ stir b B Φ K + K * ε * ‖B‖ := by
  have e : ⟪Within.ask b K z Φ, B (Within.ask b K z Φ)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ = (⟪Within.ask b K z Φ, B (Within.ask b K z Φ)⟫_ℂ - course b B Φ K z) + (course b B Φ K z - ⟪Φ, B Φ⟫_ℂ) := by ring
  rw [e, add_comm (stir b B Φ K)]
  exact (norm_add_le _ _).trans (add_le_add (happens small one e0 high apart hK hz) (calm b B Φ hK hz))

end history

section asked
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure (ι → ℂ)} [IsProbabilityMeasure ν] {b B : V →L[ℂ] V} {u : ι → V} {K : ℕ}

omit [CompleteSpace V] [DecidableEq ι] in
theorem state_map (A : V →L[ℂ] V) (u : ι → V) (x : ι → ℂ) : A (state u x) = state (fun i => A (u i)) x := by
  simp only [state, map_sum, map_smul]

/-- **The same for what is really found after asking.** In addition `K - 1` steps of the hand keep the states of the list of length one and at right angles. For a wave this holds if every state of the list has at least `K - 1` quanta in the wave (`wave_keeps`). Then no quanta are missing, and `Happens.course` is what `B` shows in the state after the clock has been asked for the time and has answered `z` (`Happens.happens` without error). The share of the states in which this differs for some answer `z` by `η` or more from what `B` shows in the unchanging state is at most `K ^ 2 ‖B‖ ^ 2 / ((D - 1) η ^ 2)`. -/
theorem asked (h : Fair ν) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (keep : Orthonormal ℂ fun i => (b ^ (K - 1)) (u i)) (hK : K ≠ 0) {η : ℝ} (η0 : 0 < η) :
    ν.real {x | ∃ z : ℂ, ‖z‖ = 1 ∧ η ≤ ‖⟪Within.ask b K z (state u x), B (Within.ask b K z (state u x))⟫_ℂ - ⟪state u x, B (state u x)⟫_ℂ‖} ≤ K ^ 2 * ‖B‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) := by
  have sm : ∀ v, ‖b v‖ ≤ ‖v‖ := fun v => (b.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  have exact : ∀ᵐ x ∂ν, ∀ z : ℂ, ‖z‖ = 1 → ⟪Within.ask b K z (state u x), B (Within.ask b K z (state u x))⟫_ℂ = course b B (state u x) K z := h.unit.mono fun x hx z hz => by
    have one : ‖state u x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ((state_norm hu x).trans hx)
    have kept : ‖(b ^ (K - 1)) (state u x)‖ ^ 2 = 1 := by rw [state_map, state_norm keep x, hx]
    have high : 1 - (0 : ℝ) ^ 2 ≤ ‖(b ^ (K - 1)) (state u x)‖ ^ 2 := by rw [kept]; norm_num
    have := happens (B := B) sm one le_rfl high com hK hz
    rwa [mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  have sub : {x | ∃ z : ℂ, ‖z‖ = 1 ∧ η ≤ ‖⟪Within.ask b K z (state u x), B (Within.ask b K z (state u x))⟫_ℂ - ⟪state u x, B (state u x)⟫_ℂ‖} ≤ᵐ[ν] {x | ∃ z : ℂ, ‖z‖ = 1 ∧ η ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} := exact.mono fun x hx ⟨z, hz, hη⟩ => ⟨z, hz, by rwa [← hx z hz]⟩
  exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae sub)).trans (nearly_all h two hu steps small com com' hK η0)

end asked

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

/-- **Clocks are common, events are rare.** `u` is a list of `D ≥ 2` states at right angles, for example a basis of the states with one energy. Each state of the list has a definite number of steps of the hand `b` (`Counted`), `‖b‖ ≤ 1`, and `B` commutes with `b` and with its adjoint. Average over all states `∑ i, x i • u i` of length one, with the average that prefers none (`haar`). Take any `η > 0`. The share of the states in which `B` differs at some moment by `η` or more from what it shows in the unchanging state is at most `K ^ 2 ‖B‖ ^ 2 / ((D - 1) η ^ 2)`. Here `K` is the number of marks on the dial, and what `B` shows at the moment `z` is the formula `Happens.course`. This formula is what `B` really shows after the clock has been asked for the time, if `K - 1` steps of the hand keep the length of the state (`Happens.happens` and `asked`). For a wave this means that every state of the list has at least `K - 1` quanta in the wave (`wave_keeps`). With fewer quanta the formula and what is found after asking differ (`swings`). -/
theorem uneventful {ψ : EuclideanSpace ℂ ι} (one : ‖ψ‖ = 1) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (hK : K ≠ 0) {η : ℝ} (η0 : 0 < η) :
    (haar ι ψ).real {x | ∃ z : ℂ, ‖z‖ = 1 ∧ η ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} ≤ K ^ 2 * ‖B‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) :=
  nearly_all (haar_fair one) two hu steps small com com' hK η0

/-- **The same at one given moment, with a smaller bound.** In addition the hand can always be set back (`b * adjoint b = 1`, true for a wave: `hand_full`). Take one moment `z` on the dial. The share of the states in which `B` differs at this moment by `η` or more from what it shows in the unchanging state is at most `(K - 1) ‖B‖ ^ 2 / ((D - 1) η ^ 2)`. -/
theorem uneventful_at {ψ : EuclideanSpace ℂ ι} (one : ‖ψ‖ = 1) (two : 2 ≤ Fintype.card ι) (hu : Orthonormal ℂ u) (steps : ∀ i, Counted b (u i)) (small : ‖b‖ ≤ 1) (full : b * adjoint b = 1) (com : B * b = b * B) (com' : B * adjoint b = adjoint b * B) (hK : K ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) {η : ℝ} (η0 : 0 < η) :
    (haar ι ψ).real {x | η ≤ ‖course b B (state u x) K z - ⟪state u x, B (state u x)⟫_ℂ‖} ≤ (K - 1) * ‖B‖ ^ 2 / ((Fintype.card ι - 1) * η ^ 2) :=
  at_moment (haar_fair one) two hu steps small full com com' hK hz η0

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

/-- The hand of a wave takes quanta out of a state with one pattern of quanta. -/
theorem hand_pow_only (k : κ) (d : ℕ) (n : κ →₀ ℕ) (w : W) : (hand k ^ d) (only (n + Finsupp.single k d) w : Field κ W) = only n w := by
  classical
  refine same fun p => ?_
  rw [hand_pow_at, only_at, only_at]
  exact if_congr (add_left_inj _) rfl rfl

/-- **With enough quanta, the steps of the hand keep a list of states of length one and at right angles.** Each state of the list has one pattern of quanta, with at least `d` quanta in the wave `k`. Then `d` steps of the hand of this wave lose nothing. -/
theorem wave_keeps {ι : Type*} (k : κ) (d : ℕ) (n : ι → κ →₀ ℕ) (w : ι → W) (enough : ∀ i, d ≤ n i k) (hu : Orthonormal ℂ fun i => (only (n i) (w i) : Field κ W)) : Orthonormal ℂ fun i => (hand k ^ d) (only (n i) (w i) : Field κ W) := by
  classical
  have le : ∀ i, Finsupp.single k d ≤ n i := fun i j => by
    by_cases h : k = j
    · subst h
      rw [Finsupp.single_eq_same]
      exact enough i
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      exact Nat.zero_le _
  have e : ∀ i, (hand k ^ d) (only (n i) (w i) : Field κ W) = only (n i - Finsupp.single k d) (w i) := fun i => by
    conv_lhs => rw [← tsub_add_cancel_of_le (le i)]
    exact hand_pow_only k d _ _
  rw [orthonormal_iff_ite] at hu ⊢
  intro i j
  rw [← hu i j, e, e, only_inner, only_inner, only_at, only_at]
  exact congrArg _ (if_congr (tsub_left_inj (le i) (le j)) rfl rfl)

omit [Countable κ] [CompleteSpace W] in
theorem beside_one : beside (κ := κ) (1 : W →L[ℂ] W) = 1 := ContinuousLinearMap.ext fun f => same fun n => by
  rw [beside_at]
  rfl

omit [Countable κ] [CompleteSpace W] in
theorem beside_single (B : W →L[ℂ] W) (n : κ →₀ ℕ) (w : W) : beside B (only n w : Field κ W) = only n (B w) := by
  classical
  refine same fun p => ?_
  rw [beside_at, only_at, only_at]
  split_ifs
  · rfl
  · rw [map_zero]

/-- The hand of a wave can always be set back: putting a quantum in and taking it out changes nothing. -/
theorem hand_full (k : κ) : hand (W := W) k * adjoint (hand (W := W) k) = 1 := by
  have e : hand (W := W) k = take (Finsupp.single k 1) := ContinuousLinearMap.ext fun f => same fun n => by rw [hand_at, take_at]
  rw [e]
  exact lower_full _

omit [Countable κ] in
theorem inner_only (f : Field κ W) (n : κ →₀ ℕ) (w : W) : ⟪f, only n w⟫_ℂ = ⟪f n, w⟫_ℂ := by rw [← inner_conj_symm, only_inner, inner_conj_symm]

end wave

section swing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {b B : V →L[ℂ] V} {Φ : V} {K : ℕ} {z c : ℂ}

/-- What a thing shows in the course of time, if the state connects it with one step of the hand only, by the number `c` in both directions. -/
theorem course_step (fw : ∀ d : ℕ, ⟪Φ, B ((b ^ d) Φ)⟫_ℂ = if d = 1 then c else 0) (bw : ∀ d : ℕ, ⟪(b ^ d) Φ, B Φ⟫_ℂ = if d = 1 then c else 0) (hK : K ≠ 0) (hz : ‖z‖ = 1) : course b B Φ K z = (K - 1 : ℂ) / K * (c * (z + conj z)) := by
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have k1 : ∀ l : ℕ, z ^ l * conj z ^ (l + 1) = conj z := fun l => by rw [pow_succ (conj z), ← mul_assoc, ← mul_pow, zz, one_pow, one_mul]
  have k2 : ∀ l : ℕ, z ^ (l + 1) * conj z ^ l = z := fun l => by rw [pow_succ z, mul_right_comm, ← mul_pow, zz, one_pow, one_mul]
  have T : ∀ l m : ℕ, tie b B Φ l m = (if m = l + 1 then c else 0) + (if l = m + 1 then c else 0) := fun l m => by
    by_cases h : l ≤ m
    · rw [tie, if_pos h, fw, if_neg (show ¬l = m + 1 by omega), add_zero]
      exact if_congr (by omega) rfl rfl
    · rw [tie, if_neg h, bw, if_neg (show ¬m = l + 1 by omega), zero_add]
      exact if_congr (by omega) rfl rfl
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
open Stored Waveclocks OneTime Within
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Two states of one energy of a field and a thing with two states `e₀` and `e₁`, if the upper state `e₁` of the thing has the energy of one quantum of the wave `k`: `m + 1` quanta and the thing below, `m` quanta and the thing above. -/
noncomputable def duo (k : κ) (m : ℕ) (e₀ e₁ : W) : Fin 2 → Field κ W := ![only (Finsupp.single k (m + 1)) e₀, only (Finsupp.single k m) e₁]

/-- The equal sum of the two states `duo`. -/
noncomputable def blend (k : κ) (m : ℕ) (e₀ e₁ : W) : Field κ W := state (duo k m e₀ e₁) fun _ => ((√2 : ℝ) : ℂ)⁻¹

omit [Countable κ] [CompleteSpace W] in
theorem blend_eq (k : κ) (m : ℕ) (e₀ e₁ : W) : blend k m e₀ e₁ = ((√2 : ℝ) : ℂ)⁻¹ • only (Finsupp.single k (m + 1)) e₀ + ((√2 : ℝ) : ℂ)⁻¹ • only (Finsupp.single k m) e₁ := by
  rw [blend, state, Fin.sum_univ_two]
  rfl

omit [Countable κ] in
theorem duo_orthonormal (k : κ) (m : ℕ) {e₀ e₁ : W} (n0 : ‖e₀‖ = 1) (n1 : ‖e₁‖ = 1) (perp : ⟪e₀, e₁⟫_ℂ = 0) : Orthonormal ℂ (duo k m e₀ e₁) := by
  classical
  have h0 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, n0]; simp
  have h1 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, n1]; simp
  have i00 : ⟪(only (Finsupp.single k (m + 1)) e₀ : Field κ W), only (Finsupp.single k (m + 1)) e₀⟫_ℂ = 1 := by rw [only_inner, only_at, if_pos rfl, h0]
  have i01 : ⟪(only (Finsupp.single k (m + 1)) e₀ : Field κ W), only (Finsupp.single k m) e₁⟫_ℂ = 0 := by rw [only_inner, only_at, apply_ite (fun w => ⟪e₀, w⟫_ℂ), perp, inner_zero_right, ite_self]
  have i10 : ⟪(only (Finsupp.single k m) e₁ : Field κ W), only (Finsupp.single k (m + 1)) e₀⟫_ℂ = 0 := by rw [only_inner, only_at, apply_ite (fun w => ⟪e₁, w⟫_ℂ), inner_eq_zero_symm.mp perp, inner_zero_right, ite_self]
  have i11 : ⟪(only (Finsupp.single k m) e₁ : Field κ W), only (Finsupp.single k m) e₁⟫_ℂ = 1 := by rw [only_inner, only_at, if_pos rfl, h1]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact i00
  · exact i01
  · exact i10
  · exact i11

omit [Countable κ] in
theorem blend_norm (k : κ) (m : ℕ) {e₀ e₁ : W} (n0 : ‖e₀‖ = 1) (n1 : ‖e₁‖ = 1) (perp : ⟪e₀, e₁⟫_ℂ = 0) : ‖blend k m e₀ e₁‖ = 1 := by
  have cn : ‖(((√2 : ℝ) : ℂ)⁻¹)‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have := state_norm (duo_orthonormal k m n0 n1 perp) fun _ => ((√2 : ℝ) : ℂ)⁻¹
  rw [Fin.sum_univ_two, cn] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (this.trans (by norm_num))

/-- Steps of the hand take quanta out of both states alike. -/
theorem hand_pow_blend (k : κ) (d m : ℕ) (e₀ e₁ : W) : (hand k ^ d) (blend k (m + d) e₀ e₁) = blend k m e₀ e₁ := by
  have a : Finsupp.single k (m + d + 1) = Finsupp.single k (m + 1) + Finsupp.single k d := by
    rw [← Finsupp.single_add]
    congr 1
    omega
  rw [blend_eq, blend_eq, map_add, map_smul, map_smul, a, Finsupp.single_add k m d, hand_pow_only, hand_pow_only]

/-- **How the equal sum connects a thing with the steps of the wave.** `τ` is any operator on the thing. Only no step and one step are connected. -/
theorem blend_ties (k : κ) (m : ℕ) (e₀ e₁ : W) (τ : W →L[ℂ] W) (d : ℕ) : ⟪blend k m e₀ e₁, beside τ ((hand k ^ d) (blend k m e₀ e₁))⟫_ℂ = 1 / 2 * ((if d = 0 then ⟪e₀, τ e₀⟫_ℂ + ⟪e₁, τ e₁⟫_ℂ else 0) + if d = 1 then ⟪e₁, τ e₀⟫_ℂ else 0) ∧ ⟪(hand k ^ d) (blend k m e₀ e₁), beside τ (blend k m e₀ e₁)⟫_ℂ = 1 / 2 * ((if d = 0 then ⟪e₀, τ e₀⟫_ℂ + ⟪e₁, τ e₁⟫_ℂ else 0) + if d = 1 then ⟪e₀, τ e₁⟫_ℂ else 0) := by
  classical
  have inj : ∀ a b : ℕ, Finsupp.single k a = Finsupp.single k b ↔ a = b := fun a b => (Finsupp.single_injective k).eq_iff
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((√2 : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  have cc : conj c * c = 1 / 2 := by
    rw [hc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have Φe : blend k m e₀ e₁ = c • only (Finsupp.single k (m + 1)) e₀ + c • only (Finsupp.single k m) e₁ := by rw [hc, blend_eq]
  set Φ : Field κ W := blend k m e₀ e₁ with hΦ
  have pt : ∀ q : κ →₀ ℕ, Φ q = (if q = Finsupp.single k (m + 1) then c • e₀ else 0) + (if q = Finsupp.single k m then c • e₁ else 0) := fun q => by
    rw [Φe, at_add, at_smul, at_smul, only_at, only_at, smul_ite, smul_ite, smul_zero]
  have v0 : ∀ d : ℕ, Φ (Finsupp.single k (m + 1) + Finsupp.single k d) = if d = 0 then c • e₀ else 0 := fun d => by
    rw [pt, ← Finsupp.single_add]
    simp only [inj]
    rw [if_neg (show ¬m + 1 + d = m by omega), add_zero]
    exact if_congr (by omega) rfl rfl
  have v1 : ∀ d : ℕ, Φ (Finsupp.single k m + Finsupp.single k d) = (if d = 1 then c • e₀ else 0) + (if d = 0 then c • e₁ else 0) := fun d => by
    rw [pt, ← Finsupp.single_add]
    simp only [inj]
    exact congrArg₂ (· + ·) (if_congr (by omega) rfl rfl) (if_congr (by omega) rfl rfl)
  have left : ∀ f : Field κ W, ⟪Φ, f⟫_ℂ = conj c * ⟪e₀, f (Finsupp.single k (m + 1))⟫_ℂ + conj c * ⟪e₁, f (Finsupp.single k m)⟫_ℂ := fun f => by
    rw [Φe, inner_add_left, inner_smul_left, inner_smul_left, only_inner, only_inner]
  have right : ∀ g : Field κ W, ⟪g, beside τ Φ⟫_ℂ = c * ⟪g (Finsupp.single k (m + 1)), τ e₀⟫_ℂ + c * ⟪g (Finsupp.single k m), τ e₁⟫_ℂ := fun g => by
    rw [Φe, map_add, map_smul, map_smul, beside_single, beside_single, inner_add_right, inner_smul_right, inner_smul_right, inner_only, inner_only]
  constructor
  · rw [left, beside_at, beside_at, hand_pow_at, hand_pow_at, v0, v1, ← cc]
    by_cases d0 : d = 0
    · have d1 : ¬d = 1 := by omega
      simp only [if_pos d0, if_neg d1, zero_add, add_zero, map_smul, inner_smul_right]
      ring
    · by_cases d1 : d = 1
      · simp only [if_neg d0, if_pos d1, zero_add, add_zero, map_smul, map_zero, inner_smul_right, inner_zero_right, mul_zero]
        ring
      · simp only [if_neg d0, if_neg d1, add_zero, map_zero, inner_zero_right, mul_zero]
  · rw [right, hand_pow_at, hand_pow_at, v0, v1, ← cc]
    by_cases d0 : d = 0
    · have d1 : ¬d = 1 := by omega
      simp only [if_pos d0, if_neg d1, zero_add, add_zero, inner_smul_left]
      ring
    · by_cases d1 : d = 1
      · simp only [if_neg d0, if_pos d1, zero_add, add_zero, inner_smul_left, inner_zero_left, mul_zero]
        ring
      · simp only [if_neg d0, if_neg d1, add_zero, inner_zero_left, mul_zero]

omit [CompleteSpace W] in
/-- The law only turns the equal sum, if the law of the thing leaves `e₀` alone and turns `e₁` as the law of the field turns one quantum of the wave. -/
theorem blend_rests (k : κ) (m : ℕ) {ω : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {e₀ e₁ : W} (r0 : ∀ t, R t e₀ = e₀) (r1 : ∀ t, R t e₁ = turn (-ω k * t) • e₁) (t : ℝ) : law ω R t (blend k m e₀ e₁) = turn (-(((m + 1 : ℕ) : ℝ) * ω k) * t) • blend k m e₀ e₁ := by
  have a0 : law ω R t (only (Finsupp.single k (m + 1)) e₀) = turn (-(((m + 1 : ℕ) : ℝ) * ω k) * t) • only (Finsupp.single k (m + 1)) e₀ := by rw [law_only, r0, energy_one]
  have a1 : law ω R t (only (Finsupp.single k m) e₁) = turn (-(((m + 1 : ℕ) : ℝ) * ω k) * t) • only (Finsupp.single k m) e₁ := by
    rw [law_only, r1, only_smul, smul_smul, ← turn_add, energy_one]
    congr 2
    push_cast
    ring
  rw [blend_eq, map_add, map_smul, map_smul, a0, a1, smul_comm, smul_comm _ (turn _) (only (Finsupp.single k m) e₁), smul_add]

/-- A thing that exchanges the two states of the thing is connected with one step of the wave only, by one half in both directions. -/
theorem blend_step (k : κ) (m : ℕ) {e₀ e₁ : W} (n0 : ‖e₀‖ = 1) (n1 : ‖e₁‖ = 1) (perp : ⟪e₀, e₁⟫_ℂ = 0) {σ : W →L[ℂ] W} (s0 : σ e₀ = e₁) (s1 : σ e₁ = e₀) (d : ℕ) : ⟪blend k m e₀ e₁, beside σ ((hand k ^ d) (blend k m e₀ e₁))⟫_ℂ = (if d = 1 then 1 / 2 else 0) ∧ ⟪(hand k ^ d) (blend k m e₀ e₁), beside σ (blend k m e₀ e₁)⟫_ℂ = if d = 1 then 1 / 2 else 0 := by
  have h0 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, n0]; simp
  have h1 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, n1]; simp
  have perp' : ⟪e₁, e₀⟫_ℂ = 0 := inner_eq_zero_symm.mp perp
  constructor
  · rw [(blend_ties k m e₀ e₁ σ d).1, s0, s1, perp, perp', h1]
    split_ifs <;> norm_num
  · rw [(blend_ties k m e₀ e₁ σ d).2, s0, s1, perp, perp', h0]
    split_ifs <;> norm_num

/-- The equal sum is at right angles to what any number of steps of the wave make of it. -/
theorem blend_free (k : κ) (m : ℕ) {e₀ e₁ : W} (perp : ⟪e₀, e₁⟫_ℂ = 0) {d : ℕ} (hd : d ≠ 0) : ⟪blend k m e₀ e₁, (hand k ^ d) (blend k m e₀ e₁)⟫_ℂ = 0 ∧ ⟪(hand k ^ d) (blend k m e₀ e₁), blend k m e₀ e₁⟫_ℂ = 0 := by
  have perp' : ⟪e₁, e₀⟫_ℂ = 0 := inner_eq_zero_symm.mp perp
  have f := (blend_ties k m e₀ e₁ 1 d).1
  have g := (blend_ties k m e₀ e₁ 1 d).2
  rw [beside_one, if_neg hd, zero_add] at f g
  simp only [ContinuousLinearMap.one_apply, perp, perp', ite_self, mul_zero] at f g
  exact ⟨f, g⟩

/-- What the exchanging thing shows by the formula `Happens.course`, for any number of quanta. -/
theorem blend_course (k : κ) (m : ℕ) {e₀ e₁ : W} (n0 : ‖e₀‖ = 1) (n1 : ‖e₁‖ = 1) (perp : ⟪e₀, e₁⟫_ℂ = 0) {σ : W →L[ℂ] W} (s0 : σ e₀ = e₁) (s1 : σ e₁ = e₀) {K : ℕ} {z : ℂ} (hK : K ≠ 0) (hz : ‖z‖ = 1) : course (hand k) (beside σ) (blend k m e₀ e₁) K z = (K - 1 : ℂ) / K * z.re := by
  rw [course_step (fun d => (blend_step k m n0 n1 perp s0 s1 d).1) (fun d => (blend_step k m n0 n1 perp s0 s1 d).2) hK hz, Complex.add_conj]
  push_cast
  ring

theorem hand_small (k : κ) (v : Field κ W) : ‖hand k v‖ ≤ ‖v‖ := (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_of_le_one_left (norm_nonneg _) (swap_small _ _))

/-- If the wave has at least `K - 1` quanta, `K - 1` steps of the hand keep the length of the equal sum. No quanta are missing. -/
theorem blend_keep (k : κ) {m : ℕ} {e₀ e₁ : W} (n0 : ‖e₀‖ = 1) (n1 : ‖e₁‖ = 1) (perp : ⟪e₀, e₁⟫_ℂ = 0) {K : ℕ} (Km : K ≤ m + 1) : ‖(hand k ^ (K - 1)) (blend k m e₀ e₁)‖ = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, m = j + (K - 1) := ⟨m - (K - 1), by omega⟩
  rw [hj, hand_pow_blend]
  exact blend_norm k j n0 n1 perp

/-- The state after the answer has length one, if the wave has at least `K - 1` quanta. -/
theorem blend_whole (k : κ) {m : ℕ} {e₀ e₁ : W} (n0 : ‖e₀‖ = 1) (n1 : ‖e₁‖ = 1) (perp : ⟪e₀, e₁⟫_ℂ = 0) {K : ℕ} {z : ℂ} (hK : K ≠ 0) (hz : ‖z‖ = 1) (Km : K ≤ m + 1) : ‖ask (hand k) K z (blend k m e₀ e₁)‖ = 1 := by
  have one := blend_norm (κ := κ) k m n0 n1 perp
  have high : 1 - (0 : ℝ) ^ 2 ≤ ‖(hand k ^ (K - 1)) (blend k m e₀ e₁)‖ ^ 2 := by rw [blend_keep k n0 n1 perp Km]; norm_num
  have same := @happens (Field κ W) _ _ (hand k) 1 (blend k m e₀ e₁) K 0 z (hand_small k) one le_rfl high (by rw [one_mul, mul_one]) hK hz
  have free : ∀ d : ℕ, 0 < d → d < K → ⟪blend k m e₀ e₁, (1 : Field κ W →L[ℂ] Field κ W) ((hand k ^ d) (blend k m e₀ e₁))⟫_ℂ = 0 ∧ ⟪(hand k ^ d) (blend k m e₀ e₁), (1 : Field κ W →L[ℂ] Field κ W) (blend k m e₀ e₁)⟫_ℂ = 0 := fun d d0 _ => by
    rw [ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply]
    exact blend_free k m perp (by omega)
  have flat := @idle (Field κ W) _ _ (hand k) 1 (blend k m e₀ e₁) K z free hK hz
  rw [mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero, flat, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply] at same
  have n2 : ‖ask (hand k) K z (blend k m e₀ e₁)‖ ^ 2 = 1 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ), same, ← norm_sq_eq_re_inner, one, one_pow]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp n2

/-- What the exchanging thing shows in the state after the answer `z`, if the wave has at least `K - 1` quanta. -/
theorem blend_found (k : κ) {m : ℕ} {e₀ e₁ : W} (n0 : ‖e₀‖ = 1) (n1 : ‖e₁‖ = 1) (perp : ⟪e₀, e₁⟫_ℂ = 0) {σ : W →L[ℂ] W} (s0 : σ e₀ = e₁) (s1 : σ e₁ = e₀) {K : ℕ} {z : ℂ} (hK : K ≠ 0) (hz : ‖z‖ = 1) (Km : K ≤ m + 1) : ⟪ask (hand k) K z (blend k m e₀ e₁), beside σ (ask (hand k) K z (blend k m e₀ e₁))⟫_ℂ = (K - 1 : ℂ) / K * z.re := by
  have one := blend_norm (κ := κ) k m n0 n1 perp
  have com : beside σ * hand (W := W) k = hand k * beside σ := (beside_swap σ 0 (Finsupp.single k 1)).eq
  have high : 1 - (0 : ℝ) ^ 2 ≤ ‖(hand k ^ (K - 1)) (blend k m e₀ e₁)‖ ^ 2 := by rw [blend_keep k n0 n1 perp Km]; norm_num
  have found := @happens (Field κ W) _ _ (hand k) (beside σ) (blend k m e₀ e₁) K 0 z (hand_small k) one le_rfl high com hK hz
  rw [mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at found
  exact found.trans (blend_course k m n0 n1 perp s0 s1 hK hz)

/-- **What is found after the wave has been asked for the time**, if it has at least `K - 1` quanta: the steps of the hand keep the length of the state, the state after the answer `z` has length one, and the exchanging thing shows `(K - 1) / K` times the real part of `z`. -/
theorem blend_asked (k : κ) {m : ℕ} {e₀ e₁ : W} (n0 : ‖e₀‖ = 1) (n1 : ‖e₁‖ = 1) (perp : ⟪e₀, e₁⟫_ℂ = 0) {σ : W →L[ℂ] W} (s0 : σ e₀ = e₁) (s1 : σ e₁ = e₀) {K : ℕ} {z : ℂ} (hK : K ≠ 0) (hz : ‖z‖ = 1) (Km : K ≤ m + 1) : ‖(hand k ^ (K - 1)) (blend k m e₀ e₁)‖ = 1 ∧ ‖ask (hand k) K z (blend k m e₀ e₁)‖ = 1 ∧ ⟪ask (hand k) K z (blend k m e₀ e₁), beside σ (ask (hand k) K z (blend k m e₀ e₁))⟫_ℂ = (K - 1 : ℂ) / K * z.re :=
  ⟨blend_keep k n0 n1 perp Km, blend_whole k n0 n1 perp hK hz Km, blend_found k n0 n1 perp s0 s1 hK hz Km⟩

/-- **With two states of one energy, something happens.** The universe is a field and a thing with two states `e₀` and `e₁` of length one, at right angles, for example an atom. The law of the thing leaves `e₀` alone and turns `e₁` as the law of the field turns one quantum of the wave `k`. So the two states `duo` of the universe have the same energy: `m + 1` quanta and the thing below, `m` quanta and the thing above. The hand is the wave `k`. The thing `σ` exchanges `e₀` and `e₁`. Then all conditions of `uneventful` hold with two states: the two states are of length one and at right angles, each has a definite number of steps of the hand, the hand does not lengthen, and `σ` commutes with the hand and with its adjoint. The equal sum `blend` of the two states has length one and the law only turns it.

What is asked: the wave is asked for the time on a dial with `K` marks, by the question `Within.ask`, and the answer is `z`. What is found: if the wave has at least `K - 1` quanta (`K ≤ m + 1`), then `K - 1` steps of the hand keep the length of the state, the state after the answer has length one, and `σ` shows in it `(K - 1) / K` times the real part of `z`. So `σ` goes from `(K - 1) / K` to `-(K - 1) / K` and back. The formula `Happens.course` gives this number for every `m`. With fewer than `K - 1` quanta it is not what is found after asking. -/
theorem swings (k : κ) (m : ℕ) {ω : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {e₀ e₁ : W} (n0 : ‖e₀‖ = 1) (n1 : ‖e₁‖ = 1) (perp : ⟪e₀, e₁⟫_ℂ = 0) {σ : W →L[ℂ] W} (s0 : σ e₀ = e₁) (s1 : σ e₁ = e₀) (r0 : ∀ t, R t e₀ = e₀) (r1 : ∀ t, R t e₁ = turn (-ω k * t) • e₁) : Orthonormal ℂ (duo k m e₀ e₁) ∧ (∀ i, Counted (hand k) (duo k m e₀ e₁ i)) ∧ ‖hand (W := W) k‖ ≤ 1 ∧ beside σ * hand k = hand k * beside σ ∧ beside σ * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * beside σ ∧ ‖blend k m e₀ e₁‖ = 1 ∧ (∀ t, law ω R t (blend k m e₀ e₁) = turn (-(((m + 1 : ℕ) : ℝ) * ω k) * t) • blend k m e₀ e₁) ∧ ∀ (K : ℕ) (z : ℂ), K ≠ 0 → ‖z‖ = 1 → course (hand k) (beside σ) (blend k m e₀ e₁) K z = (K - 1 : ℂ) / K * z.re ∧ (K ≤ m + 1 → ‖(hand k ^ (K - 1)) (blend k m e₀ e₁)‖ = 1 ∧ ‖ask (hand k) K z (blend k m e₀ e₁)‖ = 1 ∧ ⟪ask (hand k) K z (blend k m e₀ e₁), beside σ (ask (hand k) K z (blend k m e₀ e₁))⟫_ℂ = (K - 1 : ℂ) / K * z.re) := by
  refine ⟨duo_orthonormal k m n0 n1 perp, fun i => ?_, swap_small _ _, (beside_swap σ 0 (Finsupp.single k 1)).eq, ?_, blend_norm k m n0 n1 perp, blend_rests k m r0 r1, fun K z hK hz => ⟨blend_course k m n0 n1 perp s0 s1 hK hz, blend_asked k n0 n1 perp s0 s1 hK hz⟩⟩
  · fin_cases i <;> exact counted k _ _
  · have := (beside_swap σ (Finsupp.single k 1) 0).eq
    rw [← swap_star 0 (Finsupp.single k 1)] at this
    exact this

end atom

section two
open Stored Waveclocks OneTime Within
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

/-- **There is a universe with an unchanging state in which something happens.** The universe is a field with a wave `k` of any frequency, and a thing with two states whose upper state has the energy of one quantum of this wave. There are no further assumptions. Two states of this universe have the same energy: `m + 1` quanta and the thing below, `m` quanta and the thing above. All conditions of `uneventful` hold for these two states, the wave as the hand, and the thing `flip` that exchanges the two states of the thing. The equal sum `blend` of the two states has length one and the law only turns it.

What is asked: the wave is asked for the time on a dial with `K` marks, by the question `Within.ask`, and the answer is `z`. What is found: if the wave has at least `K - 1` quanta (`K ≤ m + 1`), then `K - 1` steps of the hand keep the length of the state, so no quanta are missing and `Happens.happens` holds without error. The state after the answer has length one, and `flip` shows in it `(K - 1) / K` times the real part of `z`. So with two states of one energy the bound of `uneventful` must fail, and it does: it is then `K ^ 2 ‖B‖ ^ 2 / η ^ 2`. The formula `Happens.course` gives the same number for every `m`. With fewer than `K - 1` quanta it is not what is found after asking. -/
theorem atom_swings (k : κ) (ω : κ → ℝ) (m : ℕ) : Orthonormal ℂ (duo k m low high) ∧ (∀ i, Counted (hand k) (duo k m low high i)) ∧ ‖hand (W := Atom) k‖ ≤ 1 ∧ beside flip * hand k = hand k * beside flip ∧ beside flip * adjoint (hand (W := Atom) k) = adjoint (hand (W := Atom) k) * beside flip ∧ ‖blend k m low high‖ = 1 ∧ (∀ t, law ω (own (ω k)) t (blend k m low high) = turn (-(((m + 1 : ℕ) : ℝ) * ω k) * t) • blend k m low high) ∧ ∀ (K : ℕ) (z : ℂ), K ≠ 0 → ‖z‖ = 1 → course (hand k) (beside flip) (blend k m low high) K z = (K - 1 : ℂ) / K * z.re ∧ (K ≤ m + 1 → ‖(hand k ^ (K - 1)) (blend k m low high)‖ = 1 ∧ ‖ask (hand k) K z (blend k m low high)‖ = 1 ∧ ⟪ask (hand k) K z (blend k m low high), beside flip (ask (hand k) K z (blend k m low high))⟫_ℂ = (K - 1 : ℂ) / K * z.re) := by
  refine swings k m ((only_norm _ _).trans norm_one) ((only_norm _ _).trans norm_one) ?_ ?_ ?_ (fun t => same fun i => ?_) fun t => same fun i => ?_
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
#print axioms pow_full
#print axioms Counted.across
#print axioms Counted.across'
#print axioms link_apart
#print axioms drift_inner
#print axioms course_drift
#print axioms lone_sq
#print axioms scaled_sq
#print axioms drift_entry
#print axioms entries_le
#print axioms mean_le
#print axioms mean_drift
#print axioms mean_moment
#print axioms at_moment
#print axioms history
#print axioms state_map
#print axioms asked
#print axioms orbit_continuous
#print axioms haar_moved
#print axioms haar_same
#print axioms haar_fair
#print axioms uneventful
#print axioms uneventful_at
#print axioms hand_pow_at
#print axioms counted
#print axioms only_smul
#print axioms law_only
#print axioms hand_pow_only
#print axioms wave_keeps
#print axioms beside_one
#print axioms beside_single
#print axioms hand_full
#print axioms inner_only
#print axioms course_step
#print axioms blend_eq
#print axioms duo_orthonormal
#print axioms blend_norm
#print axioms hand_pow_blend
#print axioms blend_ties
#print axioms blend_rests
#print axioms blend_step
#print axioms blend_free
#print axioms blend_course
#print axioms hand_small
#print axioms blend_keep
#print axioms blend_whole
#print axioms blend_found
#print axioms blend_asked
#print axioms swings
#print axioms only_norm
#print axioms atom_swings
end Uneventful
