import Meanlight
import Spinstates

/- **Exact energies if only finitely many patterns of quanta are allowed.** `F` is a finite set of patterns. The matter has finitely many independent states. The energy of the matter and the light is cut to the patterns in `F` (`cut`). Then there is a state with one exact energy near the energy of every pattern in `F` (`cut_state`). The mean energy of its quanta has a bound that does not depend on `F` (`cut_mean`). So the cut can be taken away later. -/
namespace Fieldcuts
open scoped InnerProductSpace
open ContinuousLinearMap MeasureTheory Stored Waveclocks Truecounts Atomlight Openfield Openlight Meanlight

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open Classical in
/-- The part of a state with the patterns in `F`. -/
noncomputable def onto (F : Finset (κ →₀ ℕ)) : Field κ W →L[ℂ] Field κ W := weigh (fun n => if n ∈ F then 1 else 0) fun n => by dsimp only; split_ifs <;> simp

open Classical in
theorem onto_at (F : Finset (κ →₀ ℕ)) (v : Field κ W) (n : κ →₀ ℕ) : onto F v n = if n ∈ F then v n else 0 := by
  rw [onto, weigh_at]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

variable [CompleteSpace W]

theorem onto_self (F : Finset (κ →₀ ℕ)) : adjoint (onto (κ := κ) (W := W) F) = onto F := ContinuousLinearMap.ext fun v => same fun n => ext_inner_left ℂ fun w => by
  classical
  rw [← only_inner, adjoint_inner_right, ← only_inner n w (onto F v)]
  have e : onto F (only n w) = if n ∈ F then only n w else 0 := same fun m => by
    rw [onto_at]
    split_ifs with h h' h'
    · rfl
    · rw [only_at, at_zero, if_neg fun e : m = n => h' (e ▸ h)]
    · rw [only_at, if_neg fun e : m = n => h (e ▸ h')]
    · rw [at_zero]
  rw [e, only_inner, onto_at]
  split_ifs
  · rw [only_inner]
  · rw [inner_zero_left, inner_zero_right]

/-- The energy of the quanta, for the patterns in `F`. -/
noncomputable def levels (f : κ → ℝ) (F : Finset (κ →₀ ℕ)) : Field κ W →L[ℂ] Field κ W := ∑ q ∈ F, (energy f q : ℂ) • onto {q}

omit [CompleteSpace W] in
open Classical in
theorem levels_at (f : κ → ℝ) (F : Finset (κ →₀ ℕ)) (v : Field κ W) (n : κ →₀ ℕ) : levels f F v n = if n ∈ F then (energy f n : ℂ) • v n else 0 := by
  rw [levels, ContinuousLinearMap.sum_apply, at_sum]
  have e : ∀ q ∈ F, (((energy f q : ℂ) • onto {q} : Field κ W →L[ℂ] Field κ W) v) n = if n = q then (energy f n : ℂ) • v n else 0 := fun q _ => by
    rw [ContinuousLinearMap.smul_apply, at_smul, onto_at]
    simp only [Finset.mem_singleton]
    split_ifs with h
    · rw [h]
    · rw [smul_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]

theorem levels_self (f : κ → ℝ) (F : Finset (κ →₀ ℕ)) : adjoint (levels (W := W) f F) = levels f F := by
  rw [levels, map_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [LinearIsometryEquiv.map_smulₛₗ, onto_self, Complex.conj_ofReal]

/-- What the matter and the waves do to each other, for at most `L` quanta, together with the energy `h` of the matter. -/
noncomputable def joint (h : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) : Field κ W →L[ℂ] Field κ W := beside h + (gives A hA L + adjoint (gives A hA L))

/-- **The energy of matter and light, cut to the patterns in `F`.** -/
noncomputable def cut (f : κ → ℝ) (h : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) (F : Finset (κ →₀ ℕ)) : Field κ W →L[ℂ] Field κ W := levels f F + onto F * (joint h A hA L * onto F)

variable {f : κ → ℝ} {h : W →L[ℂ] W} {A : κ → W →L[ℂ] W}

theorem joint_self (self : adjoint h = h) (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) : adjoint (joint h A hA L) = joint h A hA L := by
  rw [joint, map_add, map_add, adjoint_adjoint, beside_star, self, add_comm (adjoint (gives A hA L))]

theorem cut_self (self : adjoint h = h) (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) (F : Finset (κ →₀ ℕ)) : adjoint (cut f h A hA L F) = cut f h A hA L F := by
  have e : adjoint (onto F * (joint h A hA L * onto F)) = onto F * (joint h A hA L * onto F) := by
    rw [← star_eq_adjoint, star_mul, star_mul, star_eq_adjoint, star_eq_adjoint, onto_self, joint_self self, mul_assoc]
  rw [cut, map_add, levels_self, e]

/-- At the patterns with less than `L` quanta nothing is changed by the largest number `L`. -/
theorem joint_at (hA : Summable fun k => ‖A k‖ ^ 2) {L : ℕ} (v : Field κ W) {n : κ →₀ ℕ} (hn : total n + 1 ≤ L) : joint h A hA L v n = h (v n) + acts A v n := by
  rw [joint, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, at_add, at_add, beside_at, gives_at, takes_at, if_pos hn, if_pos (by omega), acts_parts hA (size_all v), add_comm (out A v n)]

theorem cut_at (hA : Summable fun k => ‖A k‖ ^ 2) {L : ℕ} {F : Finset (κ →₀ ℕ)} (hF : ∀ q ∈ F, total q + 1 ≤ L) {v : Field κ W} (hv : onto F v = v) {n : κ →₀ ℕ} (hn : n ∈ F) : cut f h A hA L F v n = (energy f n : ℂ) • v n + (h (v n) + acts A v n) := by
  rw [cut, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hv, at_add, levels_at, onto_at, if_pos hn, if_pos hn, joint_at hA v (hF n hn)]

/-- The states with the patterns in `F`. -/
noncomputable def States (κ W : Type*) [Countable κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (F : Finset (κ →₀ ℕ)) : Submodule ℂ (Field κ W) where
  carrier := {v | onto F v = v}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq] at a b ⊢
    rw [map_add, a, b]
  zero_mem' := map_zero _
  smul_mem' c v a := by
    simp only [Set.mem_setOf_eq] at a ⊢
    rw [map_smul, a]

omit [CompleteSpace W] in
theorem states_few [FiniteDimensional ℂ W] (F : Finset (κ →₀ ℕ)) : FiniteDimensional ℂ (States κ W F) := by
  classical
  let T : States κ W F →ₗ[ℂ] F → W := LinearMap.pi fun q => (spot (q : κ →₀ ℕ) : Field κ W →L[ℂ] W).toLinearMap ∘ₗ (States κ W F).subtype
  refine FiniteDimensional.of_injective T fun u v e => Subtype.ext (same fun n => ?_)
  have a : onto F (u : Field κ W) = u := u.2
  have b : onto F (v : Field κ W) = v := v.2
  rw [← a, ← b, onto_at, onto_at]
  split_ifs with hn
  · exact congrFun e ⟨n, hn⟩
  · rfl

theorem cut_stays (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) (F : Finset (κ →₀ ℕ)) (v : Field κ W) : onto F (cut f h A hA L F v) = cut f h A hA L F v := same fun n => by
  classical
  rw [onto_at]
  split_ifs with hn
  · rfl
  · rw [cut, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, at_add, levels_at, onto_at, if_neg hn, if_neg hn, add_zero]

/-- **There is an exact energy near the energy of every allowed pattern.** The distance has a bound that depends only on the number of quanta in this pattern and on the strengths, and not on `F` and `L`. -/
theorem cut_state [FiniteDimensional ℂ W] [Nontrivial W] (self : adjoint h = h) (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) {F : Finset (κ →₀ ℕ)} {q : κ →₀ ℕ} (hq : q ∈ F) :
    ∃ (E : ℝ) (u : Field κ W), ‖u‖ = 1 ∧ onto F u = u ∧ |E - energy f q| ≤ ‖h‖ + 2 * (√(∑' k, ‖A k‖ ^ 2) * √((total q : ℝ) + 1)) ∧ cut f h A hA L F u = (E : ℂ) • u := by
  classical
  obtain ⟨w, w1⟩ := exists_norm_eq W (zero_le_one : (0 : ℝ) ≤ 1)
  set x : Field κ W := only q w with hx
  have xn : ∀ n, x n = if n = q then w else 0 := fun n => only_at q w n
  have x1 : ‖x‖ = 1 := by
    have k := Cutlight.size_sum x
    have t : ∀ n, ‖x n‖ ^ 2 = if n = q then 1 else 0 := fun n => by
      rw [xn]
      split_ifs
      · rw [w1, one_pow]
      · rw [norm_zero, zero_pow two_ne_zero]
    simp only [t] at k
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ((k.unique (hasSum_ite_eq q 1)).trans (one_pow 2).symm)
  have xF : onto F x = x := same fun n => by
    rw [onto_at, xn]
    split_ifs with a b b
    · rfl
    · rfl
    · exact absurd (b ▸ hq) a
    · rfl
  have xfew : few (total q) x = x := same fun n => by
    rw [few_at, xn]
    split_ifs with a b b
    · rfl
    · rfl
    · exact absurd (by rw [b]) a
    · rfl
  have off : cut f h A hA L F x - (energy f q : ℂ) • x = onto F (joint h A hA L x) := by
    have e : levels f F x = (energy f q : ℂ) • x := same fun n => by
      rw [levels_at, at_smul, xn]
      split_ifs with a b b
      · rw [b]
      · rw [smul_zero, smul_zero]
      · exact absurd (b ▸ hq) a
      · rw [smul_zero]
    rw [cut, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, xF, e, add_sub_cancel_left]
  have small : ‖cut f h A hA L F x - (energy f q : ℂ) • x‖ ≤ ‖h‖ + 2 * (√(∑' k, ‖A k‖ ^ 2) * √((total q : ℝ) + 1)) := by
    have a := gives_less hA xfew L
    have b := takes_less hA xfew L
    have c := ((beside (κ := κ) h).le_opNorm x).trans (mul_le_mul_of_nonneg_right (beside_norm h) (norm_nonneg _))
    rw [x1, mul_one] at a b c
    rw [off]
    refine (weigh_small _).trans ?_
    rw [joint, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add c ((norm_add_le _ _).trans (add_le_add a b))).trans (le_of_eq (by ring)))
  haveI := states_few (κ := κ) (W := W) F
  let T : States κ W F →ₗ[ℂ] States κ W F := (cut f h A hA L F).toLinearMap.restrict fun v _ => cut_stays hA L F v
  have sym : T.IsSymmetric := fun u v => by
    show ⟪cut f h A hA L F u, (v : Field κ W)⟫_ℂ = ⟪(u : Field κ W), cut f h A hA L F v⟫_ℂ
    rw [← adjoint_inner_right, cut_self self]
  obtain ⟨E, u, u1, eq, near⟩ := Spinstates.near_value sym (x := ⟨x, xF⟩) x1 small
  exact ⟨E, u, u1, u.2, near, congrArg Subtype.val eq⟩

/-- **The mean energy of the quanta has a bound that does not depend on the cut.** `a` is the sum of the squares of the strengths, and every wave has at least the frequency `f₀`. -/
theorem cut_mean (hA : Summable fun k => ‖A k‖ ^ 2) {f₀ : ℝ} (f0 : 0 < f₀) (low : ∀ k, f₀ ≤ f k) {L : ℕ} {F : Finset (κ →₀ ℕ)} {E : ℝ} {u : Field κ W} (u1 : ‖u‖ = 1) (uF : onto F u = u) (eq : cut f h A hA L F u = (E : ℂ) • u) :
    (Summable fun n => energy f n * ‖u n‖ ^ 2) ∧ ∑' n, energy f n * ‖u n‖ ^ 2 ≤ 2 * (E + ‖h‖) + 4 * (∑' k, ‖A k‖ ^ 2) / f₀ ∧ E ≤ 2 * ∑' n, energy f n * ‖u n‖ ^ 2 + ‖h‖ + (∑' k, ‖A k‖ ^ 2) / f₀ := by
  classical
  have out : ∀ n ∉ F, u n = 0 := fun n hn => by rw [← uF, onto_at, if_neg hn]
  have s : HasSum (fun n => energy f n * ‖u n‖ ^ 2) (∑ n ∈ F, energy f n * ‖u n‖ ^ 2) := hasSum_sum_of_ne_finset_zero fun n hn => by rw [out n hn, norm_zero, zero_pow two_ne_zero, mul_zero]
  have t : Summable fun n => (total n : ℝ) * ‖u n‖ ^ 2 := summable_of_ne_finset_zero (s := F) fun n hn => by rw [out n hn, norm_zero, zero_pow two_ne_zero, mul_zero]
  refine ⟨s.summable, ?_⟩
  set a := ∑' k, ‖A k‖ ^ 2 with ha
  have a0 : 0 ≤ a := tsum_nonneg fun _ => sq_nonneg _
  set Q := ∑' n, energy f n * ‖u n‖ ^ 2 with hQ
  have Q0 : 0 ≤ Q := tsum_nonneg fun n => mul_nonneg (energy_pos f0 low n) (sq_nonneg _)
  have less : f₀ * ∑' n, (total n : ℝ) * ‖u n‖ ^ 2 ≤ Q := by
    rw [← tsum_mul_left]
    exact (t.mul_left f₀).tsum_le_tsum (fun n => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (total_energy low n) (sq_nonneg _)) s.summable
  have g : ‖gives A hA L u‖ ^ 2 ≤ a * Q / f₀ := by
    refine (gives_mean hA t L).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' f0).mpr less) a0
  have l : ⟪u, levels f F u⟫_ℂ = (Q : ℂ) := by
    have single : ∀ q, onto {q} u = only q (u q) := fun q => same fun n => by
      rw [onto_at, only_at]
      simp only [Finset.mem_singleton]
      split_ifs with e
      · rw [e]
      · rfl
    rw [hQ, s.tsum_eq, levels, ContinuousLinearMap.sum_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, single, ← inner_conj_symm, only_inner, inner_self_eq_norm_sq_to_K]
    simp
  have whole : (E : ℂ) = Q + (⟪u, beside h u⟫_ℂ + (⟪u, gives A hA L u⟫_ℂ + ⟪gives A hA L u, u⟫_ℂ)) := by
    have k := congrArg (fun v => ⟪u, v⟫_ℂ) eq
    simp only [cut] at k
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, uF, inner_add_right, l, ← adjoint_inner_left, onto_self, uF, joint, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_right, inner_add_right, adjoint_inner_right, inner_smul_right, inner_self_eq_norm_sq_to_K, u1] at k
    simpa using k.symm
  have b1 : ‖⟪u, beside h u⟫_ℂ‖ ≤ ‖h‖ := by
    have c := ((beside (κ := κ) h).le_opNorm u).trans (mul_le_mul_of_nonneg_right (beside_norm h) (norm_nonneg _))
    have := norm_inner_le_norm (𝕜 := ℂ) u (beside h u)
    rw [u1, one_mul] at this
    rw [u1, mul_one] at c
    exact this.trans c
  have b2 : ‖⟪u, gives A hA L u⟫_ℂ‖ ≤ ‖gives A hA L u‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) u (gives A hA L u)
    rwa [u1, one_mul] at this
  have b3 : ‖⟪gives A hA L u, u⟫_ℂ‖ ≤ ‖gives A hA L u‖ := by rwa [norm_inner_symm]
  have diff : |E - Q| ≤ ‖h‖ + 2 * ‖gives A hA L u‖ := by
    have e : ((E - Q : ℝ) : ℂ) = ⟪u, beside h u⟫_ℂ + (⟪u, gives A hA L u⟫_ℂ + ⟪gives A hA L u, u⟫_ℂ) := by
      rw [Complex.ofReal_sub, whole]
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le ⟪u, gives A hA L u⟫_ℂ ⟪gives A hA L u, u⟫_ℂ
    linarith
  set z := ‖gives A hA L u‖ with hz
  have r : a * Q / f₀ = a / f₀ * Q := by ring
  have c0 : 0 ≤ a / f₀ := by positivity
  rw [r] at g
  have z1 : 2 * z ≤ Q / 2 + 2 * (a / f₀) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [sq_nonneg (Q / 2 - 2 * (a / f₀))]
  have z2 : 2 * z ≤ Q + a / f₀ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [sq_nonneg (Q - a / f₀)]
  have d := abs_le.mp diff
  have q4 : 4 * a / f₀ = 4 * (a / f₀) := by ring
  rw [q4]
  constructor <;> linarith [d.1, d.2]

#print axioms onto_at
#print axioms onto_self
#print axioms levels_at
#print axioms levels_self
#print axioms joint_self
#print axioms cut_self
#print axioms joint_at
#print axioms cut_at
#print axioms states_few
#print axioms cut_stays
#print axioms cut_state
#print axioms cut_mean
end Fieldcuts
