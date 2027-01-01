import Accord
import Mathlib.Analysis.InnerProductSpace.PiL2

/- **Clocks that are known only through their comparisons.** In a theory with gravity the hand of a clock is not something that can be asked about. What can be asked is how the hand of one clock stands against the hand of another. So this page starts from the comparisons alone. There is a space `V` of states, and for each two clocks `i` and `j` an operator `u i j` on it, "the hand of `j` against the hand of `i`". No hands, no energy, no movement and no model are given. The only thing asked of the theory is that lengths are positive. The question is what then follows about a common time, and about comparisons that depend on the path. -/
namespace Compared
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The squared length that the comparisons give to "state `x i` with the hand of clock `i`, summed over the clocks", and the inner product that belongs to it. -/
noncomputable def form (u : ι → ι → V →L[ℂ] V) (x y : ι → V) : ℂ := ∑ i, ∑ j, ⟪x i, u i j (y j)⟫_ℂ

/-- **Comparisons in a theory with positive lengths.** A clock compared with itself gives nothing new, comparing `j` with `i` is the reverse of comparing `i` with `j`, and no combination of states and hands has a negative squared length. -/
structure Sound (u : ι → ι → V →L[ℂ] V) : Prop where
  self : ∀ i, u i i = 1
  back : ∀ i j x y, ⟪u i j x, y⟫_ℂ = ⟪x, u j i y⟫_ℂ
  positive : ∀ x : ι → V, 0 ≤ (form u x x).re

variable {u : ι → ι → V →L[ℂ] V}

theorem form_sub_left (u : ι → ι → V →L[ℂ] V) (x y z : ι → V) : form u (x - y) z = form u x z - form u y z := by
  simp [form, inner_sub_left, Finset.sum_sub_distrib]

theorem form_sub_right (u : ι → ι → V →L[ℂ] V) (x y z : ι → V) : form u x (y - z) = form u x y - form u x z := by
  simp [form, inner_sub_right, Finset.sum_sub_distrib]

theorem form_smul_left (u : ι → ι → V →L[ℂ] V) (r : ℂ) (x y : ι → V) : form u (r • x) y = conj r * form u x y := by
  simp [form, inner_smul_left, Finset.mul_sum]

theorem form_smul_right (u : ι → ι → V →L[ℂ] V) (r : ℂ) (x y : ι → V) : form u x (r • y) = r * form u x y := by
  simp [form, inner_smul_right, Finset.mul_sum]

/-- The state `v` with the hand of clock `i`, and nothing with the other hands. -/
abbrev put [DecidableEq ι] (i : ι) (v : V) : ι → V := Pi.single i v

theorem form_single [DecidableEq ι] (u : ι → ι → V →L[ℂ] V) (a b : ι) (v w : V) : form u (put a v) (put b w) = ⟪v, u a b w⟫_ℂ := by
  rw [form, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- The comparisons as an inner product that may give some things the length zero. -/
noncomputable def Sound.core (h : Sound u) : PreInnerProductSpace.Core ℂ (ι → V) where
  inner := form u
  conj_inner_symm x y := by
    simp only [form, map_sum, inner_conj_symm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h.back j i _ _
  re_inner_nonneg := h.positive
  add_left x y z := by simp [form, inner_add_left, Finset.sum_add_distrib]
  smul_left x y r := form_smul_left u r x y

/-- The inequality of Cauchy and Schwarz for the lengths that the comparisons give. -/
theorem Sound.schwarz (h : Sound u) (x y : ι → V) : ‖form u x y‖ ^ 2 ≤ (form u x x).re * (form u y y).re := by
  have a := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (ι → V) _ _ _ h.core x y
  have s : conj (form u y x) = form u x y := h.core.conj_inner_symm x y
  have b : ‖form u y x‖ = ‖form u x y‖ := by rw [← s, RCLike.norm_conj]
  have a' : ‖form u x y‖ * ‖form u y x‖ ≤ (form u x x).re * (form u y y).re := a
  rw [b] at a'
  rw [pow_two]
  exact a'

omit [Fintype ι] in
theorem nsq (x : V) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- The squared length of "`w` with the hand of `j`, minus what `i` finds of it with the hand of `i`" is the part of `w` that the comparison loses. -/
theorem Sound.gap [DecidableEq ι] (h : Sound u) (i j : ι) (w : V) :
    form u (put j w - put i (u i j w)) (put j w - put i (u i j w)) = ((‖w‖ ^ 2 - ‖u i j w‖ ^ 2 : ℝ) : ℂ) := by
  simp only [form_sub_left, form_sub_right, form_single, h.self, ContinuousLinearMap.one_apply]
  rw [← h.back i j w (u i j w), nsq, nsq]
  push_cast
  ring

/-- **What two routes of comparison differ by, against any state `z`.** -/
theorem Sound.price_inner [DecidableEq ι] (h : Sound u) (i j k : ι) (z w : V) :
    ‖⟪z, u k j w - u k i (u i j w)⟫_ℂ‖ ^ 2 ≤ ‖z‖ ^ 2 * (‖w‖ ^ 2 - ‖u i j w‖ ^ 2) := by
  have c := h.schwarz (put k z) (put j w - put i (u i j w))
  have e1 : form u (put k z) (put j w - put i (u i j w)) = ⟪z, u k j w - u k i (u i j w)⟫_ℂ := by
    rw [form_sub_right, form_single, form_single, inner_sub_right]
  have e2 : form u (put k z) (put k z) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [form_single, h.self, ContinuousLinearMap.one_apply, nsq]
  rw [e1, e2, h.gap, Complex.ofReal_re, Complex.ofReal_re] at c
  exact c

/-- **Two routes of comparison differ by at most what one comparison loses.** Compare clock `j` with clock `k` directly, or compare `j` with `i` and then `i` with `k`. On every state `w` the two results differ, in squared length, by at most the part of `w` that is lost when `j` is compared with `i`. This holds in every theory with positive lengths. -/
theorem Sound.price [DecidableEq ι] (h : Sound u) (i j k : ι) (w : V) : ‖u k j w - u k i (u i j w)‖ ^ 2 ≤ ‖w‖ ^ 2 - ‖u i j w‖ ^ 2 := by
  have c := h.price_inner i j k (u k j w - u k i (u i j w)) w
  have n : (0 : ℝ) ≤ ‖w‖ ^ 2 - ‖u i j w‖ ^ 2 := by
    have p := h.positive (put j w - put i (u i j w))
    rwa [h.gap, Complex.ofReal_re] at p
  rw [nsq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at c
  set d := ‖u k j w - u k i (u i j w)‖ ^ 2 with hd
  have d0 : 0 ≤ d := by positivity
  rcases d0.eq_or_lt with e | e
  · rw [← e]; exact n
  · rw [pow_two] at c
    exact le_of_mul_le_mul_left c e

/-- No comparison makes a state longer. -/
theorem Sound.small [DecidableEq ι] (h : Sound u) (i j : ι) (w : V) : ‖u i j w‖ ≤ ‖w‖ := by
  have := (sq_nonneg _).trans (h.price i j i w)
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-- **A comparison that loses nothing can be used as a step.** If comparing `j` with `i` keeps the length of every state, then comparing `j` with any clock `k` is the same as comparing `j` with `i` and then `i` with `k`. -/
theorem Sound.closes [DecidableEq ι] (h : Sound u) {i j : ι} (keeps : ∀ w, ‖u i j w‖ = ‖w‖) (k : ι) : u k j = u k i * u i j := by
  ext w
  have := h.price i j k w
  rw [keeps, sub_self] at this
  have z : ‖u k j w - u k i (u i j w)‖ = 0 := by
    have := sq_nonneg ‖u k j w - u k i (u i j w)‖
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm ‹_› this)
  exact sub_eq_zero.mp (norm_eq_zero.mp z)

/-- **If nothing is lost, positive lengths are the same as loops that close.** Let every comparison keep the length of every state. Then no combination has a negative squared length if and only if every route of comparison gives the same result. -/
theorem lossless [DecidableEq ι] (self : ∀ i, u i i = 1) (back : ∀ i j x y, ⟪u i j x, y⟫_ℂ = ⟪x, u j i y⟫_ℂ) (keeps : ∀ i j w, ‖u i j w‖ = ‖w‖) :
    Sound u ↔ ∀ i j k, u i j * u j k = u i k := by
  refine ⟨fun h i j k => (h.closes (keeps j k) i).symm, fun c => ⟨self, back, fun x => ?_⟩⟩
  rcases isEmpty_or_nonempty ι with e | ⟨⟨r⟩⟩
  · simp [form]
  have e : form u x x = ⟪∑ i, u r i (x i), ∑ j, u r j (x j)⟫_ℂ := by
    rw [form, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [back r i, ← c i r j]
    rfl
  rw [e, nsq, Complex.ofReal_re]
  positivity

/-- **Comparisons of hands in any larger space have positive lengths.** Let there be any space `W` with an inner product, and for each clock a map `hand i` that keeps inner products, "apply the hand of clock `i`". If `u i j` is the comparison of these hands, the comparisons are sound. -/
theorem of_hands {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (hand : ι → V →ₗ[ℂ] W) (keeps : ∀ i x y, ⟪hand i x, hand i y⟫_ℂ = ⟪x, y⟫_ℂ)
    (compare : ∀ i j x y, ⟪hand i x, hand j y⟫_ℂ = ⟪x, u i j y⟫_ℂ) : Sound u where
  self i := by
    ext y
    refine ext_inner_left (𝕜 := ℂ) fun x => ?_
    rw [← compare, keeps, ContinuousLinearMap.one_apply]
  back i j x y := by
    rw [← inner_conj_symm, ← compare, inner_conj_symm, compare]
  positive x := by
    have e : form u x x = ⟪∑ i, hand i (x i), ∑ j, hand j (x j)⟫_ℂ := by
      rw [form, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ => (compare i j _ _).symm
    rw [e, nsq, Complex.ofReal_re]
    positivity

section state
variable {Ψ : V}

/-- **How well the clocks agree in pairs, from the comparisons alone**: the average over all pairs of what the comparison shows in the state. -/
noncomputable def agreement (u : ι → ι → V →L[ℂ] V) (Ψ : V) : ℝ := (∑ i, ∑ j, (⟪Ψ, u i j Ψ⟫_ℂ).re) / (Fintype.card ι : ℝ) ^ 2

theorem agreement_eq (u : ι → ι → V →L[ℂ] V) (Ψ : V) : agreement u Ψ = (form u (fun _ => Ψ) fun _ => Ψ).re / (Fintype.card ι : ℝ) ^ 2 := by
  simp [agreement, form]

theorem Sound.agreement_nonneg (h : Sound u) (Ψ : V) : 0 ≤ agreement u Ψ := by
  rw [agreement_eq]
  exact div_nonneg (h.positive _) (by positivity)

/-- What clock `k` and clock `j` show against each other in the state. -/
noncomputable def pair (u : ι → ι → V →L[ℂ] V) (Ψ : V) (k j : ι) : ℂ := ⟪Ψ, u k j Ψ⟫_ℂ

theorem Sound.pair_conj (h : Sound u) (Ψ : V) (k j : ι) : conj (pair u Ψ k j) = pair u Ψ j k := by
  rw [pair, pair, inner_conj_symm, h.back]

theorem Sound.rest [DecidableEq ι] (h : Sound u) (hΨ : ‖Ψ‖ = 1) (i j : ι) :
    form u (put j Ψ - pair u Ψ i j • put i Ψ) (put j Ψ - pair u Ψ i j • put i Ψ) = ((1 - ‖pair u Ψ i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [form_sub_left, form_sub_right, form_smul_left, form_smul_right, form_single, h.self, ContinuousLinearMap.one_apply]
  have e : ⟪Ψ, u j i Ψ⟫_ℂ = conj (pair u Ψ i j) := (h.pair_conj Ψ i j).symm
  have n : ((‖pair u Ψ i j‖ ^ 2 : ℝ) : ℂ) = pair u Ψ i j * conj (pair u Ψ i j) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e, nsq, hΨ]
  rw [show ⟪Ψ, u i j Ψ⟫_ℂ = pair u Ψ i j from rfl]
  push_cast at n ⊢
  rw [n]
  ring

/-- **Agreement goes from pair to pair, with the angles added.** Let the state have length one. If clock `k` agrees with clock `i` and clock `j` agrees with clock `i`, then `k` and `j` agree, and the angle between them is the sum of the two angles: what `k` and `j` show against each other differs from the product of what each shows against `i` by at most the product of the two shortfalls. This holds in every theory with positive lengths, and for comparisons that depend on the path as well. -/
theorem Sound.onward [DecidableEq ι] (h : Sound u) (hΨ : ‖Ψ‖ = 1) (i j k : ι) :
    ‖pair u Ψ k j - pair u Ψ k i * pair u Ψ i j‖ ^ 2 ≤ (1 - ‖pair u Ψ i k‖ ^ 2) * (1 - ‖pair u Ψ i j‖ ^ 2) := by
  have c := h.schwarz (put k Ψ - pair u Ψ i k • put i Ψ) (put j Ψ - pair u Ψ i j • put i Ψ)
  have e : form u (put k Ψ - pair u Ψ i k • put i Ψ) (put j Ψ - pair u Ψ i j • put i Ψ) = pair u Ψ k j - pair u Ψ k i * pair u Ψ i j := by
    simp only [form_sub_left, form_sub_right, form_smul_left, form_smul_right, form_single, h.self, ContinuousLinearMap.one_apply]
    rw [nsq, hΨ, h.pair_conj]
    rw [show ⟪Ψ, u k j Ψ⟫_ℂ = pair u Ψ k j from rfl, show ⟪Ψ, u i j Ψ⟫_ℂ = pair u Ψ i j from rfl, show ⟪Ψ, u k i Ψ⟫_ℂ = pair u Ψ k i from rfl]
    push_cast
    ring
  rw [e, h.rest hΨ, h.rest hΨ, Complex.ofReal_re, Complex.ofReal_re] at c
  exact c

/-- **Nothing agrees with the clocks better than they agree with each other, in comparisons alone.** Add any further thing to the clocks, so that all comparisons together are still sound. What it shows against the clocks on average is, squared, at most the agreement of the pairs of clocks. -/
theorem needed {v : Option ι → Option ι → V →L[ℂ] V} (h : Sound v) (hΨ : ‖Ψ‖ = 1) :
    ‖(Fintype.card ι : ℂ)⁻¹ * ∑ j, ⟪Ψ, v none (some j) Ψ⟫_ℂ‖ ^ 2 ≤ agreement (fun i j => v (some i) (some j)) Ψ := by
  classical
  have c := h.schwarz (put none Ψ) (fun a : Option ι => a.elim 0 fun _ => Ψ)
  have e1 : form v (put none Ψ) (fun a : Option ι => a.elim 0 fun _ => Ψ) = ∑ j, ⟪Ψ, v none (some j) Ψ⟫_ℂ := by
    rw [form, Finset.sum_eq_single none]
    · simp [Fintype.sum_option]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  have e2 : form v (put none Ψ) (put none Ψ) = 1 := by
    rw [form_single, h.self, ContinuousLinearMap.one_apply, nsq, hΨ]
    simp
  have e3 : form v (fun a : Option ι => a.elim 0 fun _ => Ψ) (fun a : Option ι => a.elim 0 fun _ => Ψ) = ∑ i, ∑ j, ⟪Ψ, v (some i) (some j) Ψ⟫_ℂ := by
    simp [form, Fintype.sum_option]
  rw [e1, e2, e3, Complex.one_re, one_mul] at c
  rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast, agreement, div_eq_inv_mul, inv_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using c
end state

#print axioms form_sub_left
#print axioms form_sub_right
#print axioms form_smul_left
#print axioms form_smul_right
#print axioms form_single
#print axioms Sound.schwarz
#print axioms nsq
#print axioms Sound.gap
#print axioms Sound.price_inner
#print axioms Sound.price
#print axioms Sound.small
#print axioms Sound.closes
#print axioms lossless
#print axioms of_hands
#print axioms agreement_eq
#print axioms Sound.agreement_nonneg
#print axioms Sound.pair_conj
#print axioms Sound.rest
#print axioms Sound.onward
#print axioms needed
end Compared
