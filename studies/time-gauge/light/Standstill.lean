import Anymatter
import Boxlaw

/- **If hardly anything happens, then nothing acts.** Matter is in moving light, in several cases (histories) at once. The mean of a quantity `B` of the matter changes at a rate. This rate is a sum of terms: one from the matter alone, and one for each wave, which turns with the frequency of this wave. If `B` and all its rates hardly change during a long time, then each of these terms is nearly zero by itself, because terms with different frequencies cannot cancel for long (`quiet`, `still_light`, `still_alone`). -/
namespace Standstill
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn turn_norm turn_add)
open Inlight (Evolves drive)

section calculus
variable {J α : Type*} [Fintype J] [DecidableEq α] {A : Finset α} {a₀ : α} {m : J → ℝ → ℂ} {y : J → α → ℝ → ℂ} {q : J → α → ℂ} {ν : α → ℝ}

theorem phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨1, norm_one, by rw [h, norm_zero, mul_zero, Complex.ofReal_zero]⟩
  · have n : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    refine ⟨conj z / ‖z‖, by rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)], ?_⟩
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_assoc, div_self n, mul_one]

theorem turn_zero : turn 0 = 1 := by simp [turn]

/-- The terms that turn against the chosen one, added up over the time. -/
noncomputable def rest (A : Finset α) (a₀ : α) (y : J → α → ℝ → ℂ) (q : J → α → ℂ) (ν : α → ℝ) (j : J) (t : ℝ) : ℂ := ∑ a ∈ A.erase a₀, q j a * y j a 0 * (turn ((ν a - ν a₀) * t) / (Complex.I * ((ν a - ν a₀ : ℝ) : ℂ)))

omit [Fintype J] in
theorem rest_moves {γ : ℝ} (γ0 : 0 < γ) (gap : ∀ a ∈ A, a ≠ a₀ → γ ≤ |ν a - ν a₀|) (j : J) (t : ℝ) : HasDerivAt (rest A a₀ y q ν j) (∑ a ∈ A.erase a₀, q j a * y j a 0 * turn ((ν a - ν a₀) * t)) t := by
  refine HasDerivAt.fun_sum fun a ha => ?_
  have ne : ((ν a - ν a₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun z => by
    have := gap a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
    rw [z, abs_zero] at this
    linarith
  have d := ((Anyroom.turn_moves (ν a - ν a₀) t).div_const (Complex.I * ((ν a - ν a₀ : ℝ) : ℂ))).const_mul (q j a * y j a 0)
  rwa [mul_div_right_comm, div_self (mul_ne_zero Complex.I_ne_zero ne), one_mul] at d

omit [Fintype J] in
theorem rest_small (q1 : ∀ j a, ‖q j a‖ ≤ 1) {γ : ℝ} (γ0 : 0 < γ) (gap : ∀ a ∈ A, a ≠ a₀ → γ ≤ |ν a - ν a₀|) (j : J) (t : ℝ) : ‖rest A a₀ y q ν j t‖ ≤ ∑ a ∈ A.erase a₀, ‖y j a 0‖ / γ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [norm_mul, norm_mul, norm_div, turn_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_one_div]
  exact div_le_div₀ (norm_nonneg _) (mul_le_of_le_one_left (norm_nonneg _) (q1 j a)) γ0 (gap a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha))

/-- One path, seen from the chosen term. -/
noncomputable def seen (A : Finset α) (a₀ : α) (m : J → ℝ → ℂ) (y : J → α → ℝ → ℂ) (q : J → α → ℂ) (ν : α → ℝ) (j : J) (t : ℝ) : ℂ := turn (-ν a₀ * t) * (m j t - m j 0) - t * (q j a₀ * y j a₀ 0) - rest A a₀ y q ν j t

omit [Fintype J] in
theorem seen_moves (h₀ : a₀ ∈ A) (moves : ∀ j t, HasDerivAt (m j) (∑ a ∈ A, q j a * turn (ν a * t) * y j a t) t) {γ : ℝ} (γ0 : 0 < γ) (gap : ∀ a ∈ A, a ≠ a₀ → γ ≤ |ν a - ν a₀|) (j : J) (t : ℝ) :
    HasDerivAt (seen A a₀ m y q ν j) (Complex.I * ((-ν a₀ : ℝ) : ℂ) * turn (-ν a₀ * t) * (m j t - m j 0) + ∑ a ∈ A, q j a * turn ((ν a - ν a₀) * t) * (y j a t - y j a 0)) t := by
  have d1 := (Anyroom.turn_moves (-ν a₀) t).mul ((moves j t).sub_const (m j 0))
  have d2 : HasDerivAt (fun t : ℝ => (t : ℂ) * (q j a₀ * y j a₀ 0)) (q j a₀ * y j a₀ 0) t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (q j a₀ * y j a₀ 0)
  refine ((d1.sub d2).sub (rest_moves γ0 gap j t)).congr_deriv ?_
  have e : ∀ a, turn (-ν a₀ * t) * (q j a * turn (ν a * t) * y j a t) = q j a * turn ((ν a - ν a₀) * t) * y j a t := fun a => by
    rw [show (ν a - ν a₀) * t = -ν a₀ * t + ν a * t by ring, turn_add]; ring
  have s : ∑ a ∈ A, q j a * turn ((ν a - ν a₀) * t) * y j a 0 = q j a₀ * y j a₀ 0 + ∑ a ∈ A.erase a₀, q j a * y j a 0 * turn ((ν a - ν a₀) * t) := by
    rw [← Finset.add_sum_erase A _ h₀, sub_self, zero_mul, turn_zero, mul_one]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  simp only [mul_sub, Finset.sum_sub_distrib, s, Finset.mul_sum, e]
  ring

/-- **What does not change is not pushed.** The numbers `m j` change at rates that are sums of terms `y j a`, and each term turns at a rate `ν a` of its own. Choose one of them, `a₀`. If during a long time `T` neither the `m j` nor the terms change much, then the chosen term was small from the beginning. -/
theorem quiet (h₀ : a₀ ∈ A) (moves : ∀ j t, HasDerivAt (m j) (∑ a ∈ A, q j a * turn (ν a * t) * y j a t) t) (q1 : ∀ j a, ‖q j a‖ ≤ 1) {γ : ℝ} (γ0 : 0 < γ) (gap : ∀ a ∈ A, a ≠ a₀ → γ ≤ |ν a - ν a₀|)
    {T Y : ℝ} (T0 : 0 < T) (calm : ∀ t, 0 ≤ t → t ≤ T → |ν a₀| * ∑ j, ‖m j t - m j 0‖ + ∑ a ∈ A, ∑ j, ‖y j a t - y j a 0‖ ≤ Y) :
    ∑ j, ‖q j a₀ * y j a₀ 0‖ ≤ Y + (∑ j, ‖m j T - m j 0‖ + 2 * ∑ a ∈ A.erase a₀, (∑ j, ‖y j a 0‖) / γ) / T := by
  choose u u1 hu using fun j => phase (q j a₀ * y j a₀ 0)
  have bound : ∀ t ∈ Set.Ico 0 T, ‖∑ j, u j * (Complex.I * ((-ν a₀ : ℝ) : ℂ) * turn (-ν a₀ * t) * (m j t - m j 0) + ∑ a ∈ A, q j a * turn ((ν a - ν a₀) * t) * (y j a t - y j a 0))‖ ≤ Y := fun t ht => by
    refine le_trans ?_ (calm t ht.1 ht.2.le)
    rw [Finset.sum_comm (s := A), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, u1, one_mul]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)))
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, turn_norm, Complex.norm_real, Real.norm_eq_abs, abs_neg, one_mul, mul_one]
    · rw [norm_mul, norm_mul, turn_norm, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (q1 j a)
  have far := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => ∑ j, u j * seen A a₀ m y q ν j t) (a := 0) (b := T) (fun t _ => (HasDerivAt.fun_sum fun j _ => (seen_moves h₀ moves γ0 gap j t).const_mul (u j)).hasDerivWithinAt) bound T (Set.right_mem_Icc.mpr T0.le)
  rw [sub_zero] at far
  have split : ((T * ∑ j, ‖q j a₀ * y j a₀ 0‖ : ℝ) : ℂ) = ∑ j, u j * (turn (-ν a₀ * T) * (m j T - m j 0) - (rest A a₀ y q ν j T - rest A a₀ y q ν j 0)) - (∑ j, u j * seen A a₀ m y q ν j T - ∑ j, u j * seen A a₀ m y q ν j 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hu j, seen, seen, sub_self, mul_zero, Complex.ofReal_zero, zero_mul]
    ring
  have size : ‖∑ j, u j * (turn (-ν a₀ * T) * (m j T - m j 0) - (rest A a₀ y q ν j T - rest A a₀ y q ν j 0))‖ ≤ ∑ j, ‖m j T - m j 0‖ + 2 * ∑ a ∈ A.erase a₀, (∑ j, ‖y j a 0‖) / γ := by
    have e : ∑ a ∈ A.erase a₀, (∑ j, ‖y j a 0‖) / γ = ∑ j, ∑ a ∈ A.erase a₀, ‖y j a 0‖ / γ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_div _ _ _
    rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, u1, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul, turn_norm, one_mul]) ((norm_sub_le _ _).trans ?_))
    rw [two_mul]
    exact add_le_add (rest_small q1 γ0 gap j T) (rest_small q1 γ0 gap j 0)
  have total := congrArg norm split
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg T0.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))] at total
  have := total.le.trans ((norm_sub_le _ _).trans (add_le_add size far))
  rw [← mul_le_mul_iff_right₀ T0, mul_add, mul_div_cancel₀ _ T0.ne']
  linarith

end calculus

section law
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {U₀ M : ℝ → V ≃ₗᵢ[ℂ] V} {K : ℝ → V →L[ℂ] V} {B C : V →L[ℂ] V}

/-- The quantity `B`, carried along by the law `U₀` for the time `t`. -/
noncomputable def carried (U₀ : ℝ → V ≃ₗᵢ[ℂ] V) (B : V →L[ℂ] V) (t : ℝ) : V →L[ℂ] V := ((U₀ t).symm.toContinuousLinearEquiv : V →L[ℂ] V) * B * ((U₀ t).toContinuousLinearEquiv : V →L[ℂ] V)

omit [CompleteSpace V] in
theorem carried_at (t : ℝ) (x : V) : carried U₀ B t x = (U₀ t).symm (B (U₀ t x)) := rfl

/-- **How a quantity changes if the matter is left to itself.** `C` is the rate at which `B` changes under the law `U₀`. If `h` is the energy behind `U₀`, then `C` is `i (h B - B h)`. -/
def Rate (U₀ : ℝ → V ≃ₗᵢ[ℂ] V) (B C : V →L[ℂ] V) : Prop := ∀ t, HasDerivAt (carried U₀ B) (carried U₀ C t) t

/-- The mean of `B` at the time `t`, for the start `x` and the law `M`. -/
noncomputable def mean (M : ℝ → V ≃ₗᵢ[ℂ] V) (x : V) (B : V →L[ℂ] V) (t : ℝ) : ℂ := ⟪M t x, B (M t x)⟫_ℂ

omit [CompleteSpace V] in
theorem mean_le (x : V) (B : V →L[ℂ] V) (t : ℝ) : ‖mean M x B t‖ ≤ ‖B‖ * ‖x‖ ^ 2 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, sq]
  calc _ ≤ ‖x‖ * (‖B‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((B.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])) (norm_nonneg _)
    _ = _ := by ring

/-- The rate of a mean. It has a part from the law of the matter alone and a part from the additional energy `K`. -/
theorem mean_moves (hU : Evolves U₀ M K) (r : Rate U₀ B C) (x : V) (t : ℝ) : HasDerivAt (mean M x B) (mean M x C t + Complex.I * mean M x (K t * B - B * K t) t) t := by
  have d := hU.moves x t
  have a := ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (r t)).clm_apply d
  have i := d.inner ℂ a
  have e : mean M x B = fun t => ⟪(U₀ t).symm (M t x), (carried U₀ B t) ((U₀ t).symm (M t x))⟫_ℂ := funext fun t => by
    rw [carried_at, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.inner_map_map, mean]
  rw [e]
  refine i.congr_deriv ?_
  show ⟪(U₀ t).symm (M t x), carried U₀ C t ((U₀ t).symm (M t x)) + carried U₀ B t (-Complex.I • (U₀ t).symm (K t (M t x)))⟫_ℂ + ⟪-Complex.I • (U₀ t).symm (K t (M t x)), carried U₀ B t ((U₀ t).symm (M t x))⟫_ℂ = _
  rw [map_smul]
  simp only [carried_at, LinearIsometryEquiv.apply_symm_apply, inner_add_right, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, mean, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, inner_sub_right]
  have k : ⟪M t x, K t (B (M t x))⟫_ℂ = ⟪K t (M t x), B (M t x)⟫_ℂ := by rw [← adjoint_inner_left, hU.sym]
  rw [k, map_neg, Complex.conj_I, neg_neg]
  ring

end law

section light
variable {κ : Type*} [DecidableEq κ] {J : Type*} [Fintype J] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {U₀ : ℝ → V ≃ₗᵢ[ℂ] V} {M : J → ℝ → V ≃ₗᵢ[ℂ] V} {x : J → V} {g : κ → V →L[ℂ] V} {f : κ → ℝ} {s : Finset κ} {w : J → κ → ℂ} {B C : V →L[ℂ] V}

/-- What the operator `A` does to the quantity `B`. If it is zero, `A` leaves the means of `B` alone. -/
def acts (A B : V →L[ℂ] V) : V →L[ℂ] V := A * B - B * A

omit [CompleteSpace V] in
theorem acts_norm (A B : V →L[ℂ] V) : ‖acts A B‖ ≤ 2 * (‖A‖ * ‖B‖) := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le A B, (norm_mul_le B A).trans_eq (mul_comm _ _)]

/-- The rates of a quantity: `none` is the matter alone, and each wave has two, one for each direction. -/
noncomputable def pushes (g : κ → V →L[ℂ] V) (B C : V →L[ℂ] V) : Option (κ × Bool) → V →L[ℂ] V
  | none => C
  | some (k, false) => acts (g k) B
  | some (k, true) => acts (adjoint (g k)) B

/-- How fast each of them turns. -/
def speeds (f : κ → ℝ) : Option (κ × Bool) → ℝ
  | none => 0
  | some (k, false) => -f k
  | some (k, true) => f k

/-- How strong each of them is. -/
noncomputable def shares (w : κ → ℂ) : Option (κ × Bool) → ℂ
  | none => 1
  | some (k, false) => Complex.I * w k
  | some (k, true) => Complex.I * conj (w k)

/-- All of them. -/
def all (s : Finset κ) : Finset (Option (κ × Bool)) := Finset.insertNone (s ×ˢ Finset.univ)

omit [DecidableEq κ] in
theorem over {R : Type*} [AddCommMonoid R] (F : Option (κ × Bool) → R) : ∑ a ∈ all s, F a = F none + ∑ k ∈ s, (F (some (k, false)) + F (some (k, true))) := by
  rw [all, Finset.sum_insertNone, Finset.sum_product]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [Fintype.sum_bool, add_comm])

omit [CompleteSpace V] in
theorem mean_add (N : ℝ → V ≃ₗᵢ[ℂ] V) (v : V) (A B : V →L[ℂ] V) (t : ℝ) : mean N v (A + B) t = mean N v A t + mean N v B t := inner_add_right _ _ _

omit [CompleteSpace V] in
theorem mean_smul (N : ℝ → V ≃ₗᵢ[ℂ] V) (v : V) (c : ℂ) (B : V →L[ℂ] V) (t : ℝ) : mean N v (c • B) t = c * mean N v B t := inner_smul_right _ _ _

omit [CompleteSpace V] [DecidableEq κ] in
theorem mean_sum (N : ℝ → V ≃ₗᵢ[ℂ] V) (v : V) (F : κ → V →L[ℂ] V) (t : ℝ) : mean N v (∑ k ∈ s, F k) t = ∑ k ∈ s, mean N v (F k) t := by
  simp only [mean, ContinuousLinearMap.sum_apply, inner_sum]

omit [DecidableEq κ] in
theorem driven (a : κ → ℂ) (t : ℝ) : drive g (fun k => -f k) s a t * B - B * drive g (fun k => -f k) s a t = ∑ k ∈ s, ((a k * turn (-f k * t)) • acts (g k) B + (conj (a k) * turn (f k * t)) • acts (adjoint (g k)) B) := by
  have c : ∀ k, conj (turn (-f k * t)) = turn (f k * t) := fun k => by rw [turn, turn, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring_nf
  rw [drive, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smulₛₗ, map_mul, c, acts, acts]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

omit [DecidableEq κ] in
/-- The rate of a mean of the matter in moving light, term by term. -/
theorem light_moves {N : ℝ → V ≃ₗᵢ[ℂ] V} {a : κ → ℂ} (h : Evolves U₀ N (drive g (fun k => -f k) s a)) (r : Rate U₀ B C) (v : V) (t : ℝ) :
    HasDerivAt (mean N v B) (∑ b ∈ all s, shares a b * turn (speeds f b * t) * mean N v (pushes g B C b) t) t := by
  refine (mean_moves h r v t).congr_deriv ?_
  rw [driven, mean_sum, over, Finset.mul_sum]
  simp only [shares, speeds, pushes, mean_add, mean_smul, zero_mul, turn_zero, one_mul]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)

/-- **How much the mean of `B` has changed** from the time zero to the time `t`, added up over the histories. The history `j` starts at `x j` and follows the law `M j`. -/
noncomputable def stir (M : J → ℝ → V ≃ₗᵢ[ℂ] V) (x : J → V) (B : V →L[ℂ] V) (t : ℝ) : ℝ := ∑ j, ‖mean (M j) (x j) B t - mean (M j) (x j) B 0‖

/-- **How much has happened to `B` and its rates.** It is `c` times the change of `B`, and the changes of its rates: of the rate `C` of the matter alone, and of what each wave does to `B`. -/
noncomputable def bustle (M : J → ℝ → V ≃ₗᵢ[ℂ] V) (x : J → V) (g : κ → V →L[ℂ] V) (s : Finset κ) (B C : V →L[ℂ] V) (c t : ℝ) : ℝ := c * stir M x B t + (stir M x C t + ∑ k ∈ s, (stir M x (acts (g k) B) t + stir M x (acts (adjoint (g k)) B) t))

/-- The largest value that all rates can have together. -/
noncomputable def load (g : κ → V →L[ℂ] V) (s : Finset κ) (B C : V →L[ℂ] V) : ℝ := ‖C‖ + ∑ k ∈ s, 4 * (‖g k‖ * ‖B‖)

omit [DecidableEq κ] in
theorem load_all : ∑ a ∈ all s, ‖pushes g B C a‖ ≤ load g s B C := by
  rw [over, load]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  have h1 := acts_norm (g k) B
  have h2 := acts_norm (adjoint (g k)) B
  rw [LinearIsometryEquiv.norm_map] at h2
  show ‖acts (g k) B‖ + ‖acts (adjoint (g k)) B‖ ≤ _
  linarith

omit [CompleteSpace V] in
theorem means_le (one : ∑ j, ‖x j‖ ^ 2 = 1) (B : V →L[ℂ] V) (t : ℝ) : ∑ j, ‖mean (M j) (x j) B t‖ ≤ ‖B‖ :=
  (Finset.sum_le_sum fun j _ => mean_le (x j) B t).trans_eq (by rw [← Finset.mul_sum, one, mul_one])

omit [CompleteSpace V] in
theorem stir_le (one : ∑ j, ‖x j‖ ^ 2 = 1) (B : V →L[ℂ] V) (t : ℝ) : stir M x B t ≤ 2 * ‖B‖ :=
  (Finset.sum_le_sum fun j _ => norm_sub_le _ _).trans (by rw [Finset.sum_add_distrib, two_mul]; exact add_le_add (means_le one B t) (means_le one B 0))

/-- One of the rates, if hardly anything happens. -/
theorem one_rate (h : ∀ j, Evolves U₀ (M j) (drive g (fun k => -f k) s (w j))) (w1 : ∀ j k, ‖w j k‖ ≤ 1) (one : ∑ j, ‖x j‖ ^ 2 = 1) (r : Rate U₀ B C) {a₀ : Option (κ × Bool)} (h₀ : a₀ ∈ all s) {γ : ℝ} (γ0 : 0 < γ) (gap : ∀ a ∈ all s, a ≠ a₀ → γ ≤ |speeds f a - speeds f a₀|)
    {T Y : ℝ} (T0 : 0 < T) (calm : ∀ t, 0 ≤ t → t ≤ T → bustle M x g s B C |speeds f a₀| t ≤ Y) : ∑ j, ‖shares (w j) a₀ * mean (M j) (x j) (pushes g B C a₀) 0‖ ≤ Y + (2 * ‖B‖ + 2 * (load g s B C / γ)) / T := by
  have q1 : ∀ j a, ‖shares (w j) a‖ ≤ 1 := fun j a => by
    rcases a with _ | ⟨k, _ | _⟩
    · exact norm_one.le
    · rw [shares, norm_mul, Complex.norm_I, one_mul]; exact w1 j k
    · rw [shares, norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj]; exact w1 j k
  refine (quiet (Y := Y) (y := fun j a => mean (M j) (x j) (pushes g B C a)) (q := fun j => shares (w j)) (ν := speeds f) h₀ (fun j t => light_moves (h j) r (x j) t) q1 γ0 gap T0 fun t t0 tT => ?_).trans ?_
  · have c := calm t t0 tT
    rw [over]
    exact c
  · refine add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add (stir_le one B T) ?_) T0.le)
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ load_all) γ0.le
    exact (Finset.sum_le_sum fun a _ => means_le one _ 0).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => norm_nonneg _)

/-- The frequencies of the waves in `s` are at least `γ`, and they are apart by at least `γ`. -/
structure Apart (f : κ → ℝ) (s : Finset κ) (γ : ℝ) : Prop where
  pos : 0 < γ
  high : ∀ k ∈ s, γ ≤ f k
  apart : ∀ k ∈ s, ∀ i ∈ s, k ≠ i → γ ≤ |f k - f i|

/-- **If hardly anything happens, the light does hardly anything.** The matter follows the laws `M j` in moving light. If `B` and its rates change by at most `Y` during a long time `T`, then what the wave `i` does to `B` is at most `Y` as well, up to an error that goes away with `T`. -/
theorem still_light (h : ∀ j, Evolves U₀ (M j) (drive g (fun k => -f k) s (w j))) (w1 : ∀ j k, ‖w j k‖ ≤ 1) (one : ∑ j, ‖x j‖ ^ 2 = 1) (r : Rate U₀ B C) {γ : ℝ} (ap : Apart f s γ) {i : κ} (hi : i ∈ s)
    {T Y : ℝ} (T0 : 0 < T) (calm : ∀ t, 0 ≤ t → t ≤ T → bustle M x g s B C (f i) t ≤ Y) : ∑ j, ‖w j i‖ * ‖mean (M j) (x j) (acts (g i) B) 0‖ ≤ Y + (2 * ‖B‖ + 2 * (load g s B C / γ)) / T := by
  have fi := ap.pos.trans_le (ap.high i hi)
  have := one_rate (a₀ := some (i, false)) h w1 one r (Finset.mem_insertNone.mpr fun a ha => by cases ha; exact Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩) ap.pos (fun a ha ne => ?_) T0 (Y := Y) (fun t t0 tT => by rw [speeds, abs_neg, abs_of_pos fi]; exact calm t t0 tT)
  · simpa only [shares, pushes, norm_mul, Complex.norm_I, one_mul] using this
  · rcases a with _ | ⟨k, _ | _⟩
    · rw [speeds, speeds, sub_neg_eq_add, zero_add, abs_of_pos fi]; exact ap.high i hi
    · have hk : k ∈ s := (Finset.mem_product.mp (Finset.mem_insertNone.mp ha _ rfl)).1
      rw [speeds, speeds, show -f k - -f i = f i - f k by ring]
      exact ap.apart i hi k hk fun e => ne (by rw [e])
    · have hk : k ∈ s := (Finset.mem_product.mp (Finset.mem_insertNone.mp ha _ rfl)).1
      have := ap.high k hk
      rw [speeds, speeds, sub_neg_eq_add, abs_of_pos (by linarith [ap.pos])]
      linarith

/-- **If hardly anything happens, the matter would not change by itself either.** -/
theorem still_alone (h : ∀ j, Evolves U₀ (M j) (drive g (fun k => -f k) s (w j))) (w1 : ∀ j k, ‖w j k‖ ≤ 1) (one : ∑ j, ‖x j‖ ^ 2 = 1) (r : Rate U₀ B C) {γ : ℝ} (ap : Apart f s γ)
    {T Y : ℝ} (T0 : 0 < T) (calm : ∀ t, 0 ≤ t → t ≤ T → bustle M x g s B C 0 t ≤ Y) : ∑ j, ‖mean (M j) (x j) C 0‖ ≤ Y + (2 * ‖B‖ + 2 * (load g s B C / γ)) / T := by
  have := one_rate (a₀ := none) h w1 one r (Finset.none_mem_insertNone) ap.pos (fun a ha ne => ?_) T0 (Y := Y) (fun t t0 tT => by rw [speeds, abs_zero]; exact calm t t0 tT)
  · simpa only [shares, pushes, one_mul] using this
  · rcases a with _ | ⟨k, _ | _⟩
    · exact absurd rfl ne
    · have hk : k ∈ s := (Finset.mem_product.mp (Finset.mem_insertNone.mp ha _ rfl)).1
      rw [speeds, speeds, sub_zero, abs_neg]
      exact (ap.high k hk).trans (le_abs_self _)
    · have hk : k ∈ s := (Finset.mem_product.mp (Finset.mem_insertNone.mp ha _ rfl)).1
      rw [speeds, speeds, sub_zero]
      exact (ap.high k hk).trans (le_abs_self _)

end light

#print axioms phase
#print axioms turn_zero
#print axioms rest_moves
#print axioms rest_small
#print axioms seen_moves
#print axioms quiet
#print axioms carried_at
#print axioms mean_le
#print axioms mean_moves
#print axioms acts_norm
#print axioms over
#print axioms mean_add
#print axioms mean_smul
#print axioms mean_sum
#print axioms driven
#print axioms light_moves
#print axioms load_all
#print axioms means_le
#print axioms stir_le
#print axioms one_rate
#print axioms still_light
#print axioms still_alone
end Standstill
