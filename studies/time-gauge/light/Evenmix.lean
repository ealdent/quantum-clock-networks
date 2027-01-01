import Friedmann
import Mathlib.LinearAlgebra.Trace

/- **Matter on which nothing acts any more has all its levels with the same chance.** Matter with finitely many levels is acted on by some operators `A i`. It is `Whole` if no quantity of the matter is left alone by all of them, except the numbers. Then every quantity whose mean over all levels is zero is a sum of changes `A i * B - B * A i` (`all_changes`). So if the means of all these changes are small in some state, then each mean in this state is nearly the plain mean over all levels (`nearly_even`), and if the means of the changes are zero, then it is exactly the plain mean (`even`). For the atom with two levels all is written out (`atom_whole`, `atom_tells`). Matter in thermal equilibrium at a finite temperature is not in such a state (`warm_moves`). -/
namespace Evenmix
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Friedmann (step step_at)

section whole
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {ι : Type*}

/-- The sum of the means of `X` in all levels. -/
noncomputable def tr (X : Q →L[ℂ] Q) : ℂ := LinearMap.trace ℂ Q (X : Q →ₗ[ℂ] Q)

/-- **Matter without a part that is left alone.** Only the numbers commute with all `A i` and their reverses. -/
def Whole (A : ι → Q →L[ℂ] Q) : Prop := ∀ X : Q →L[ℂ] Q, (∀ i, A i * X = X * A i ∧ adjoint (A i) * X = X * adjoint (A i)) → ∃ c : ℂ, X = c • (1 : Q →L[ℂ] Q)

omit [CompleteSpace Q] in
theorem tr_add (X Y : Q →L[ℂ] Q) : tr (X + Y) = tr X + tr Y := map_add (LinearMap.trace ℂ Q) _ _

omit [CompleteSpace Q] in
theorem tr_sub (X Y : Q →L[ℂ] Q) : tr (X - Y) = tr X - tr Y := map_sub (LinearMap.trace ℂ Q) _ _

omit [CompleteSpace Q] in
theorem tr_smul (c : ℂ) (X : Q →L[ℂ] Q) : tr (c • X) = c * tr X := map_smul (LinearMap.trace ℂ Q) c _

omit [CompleteSpace Q] in
theorem tr_swap (X Y : Q →L[ℂ] Q) : tr (X * Y) = tr (Y * X) := LinearMap.trace_mul_comm ℂ (X : Q →ₗ[ℂ] Q) (Y : Q →ₗ[ℂ] Q)

variable [FiniteDimensional ℂ Q]

omit [CompleteSpace Q] in
theorem tr_one : tr (1 : Q →L[ℂ] Q) = Module.finrank ℂ Q := LinearMap.trace_one ℂ Q

omit [CompleteSpace Q] in
theorem tr_sum (X : Q →L[ℂ] Q) : tr X = ∑ j, ⟪stdOrthonormalBasis ℂ Q j, X (stdOrthonormalBasis ℂ Q j)⟫_ℂ := by
  rw [tr, LinearMap.trace_eq_matrix_trace ℂ (stdOrthonormalBasis ℂ Q).toBasis]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rfl

omit [CompleteSpace Q] in
theorem tr_step (u v : Q) : tr (step u v) = ⟪u, v⟫_ℂ := by
  rw [tr_sum, ← OrthonormalBasis.sum_inner_mul_inner (stdOrthonormalBasis ℂ Q) u v]
  exact Finset.sum_congr rfl fun j _ => by rw [step_at, inner_smul_right]

omit [CompleteSpace Q] in
theorem tr_le (X : Q →L[ℂ] Q) : ‖tr X‖ ≤ Module.finrank ℂ Q * ‖X‖ := by
  rw [tr_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖X‖) fun j _ => ?_).trans_eq (by simp))
  refine (norm_inner_le_norm _ _).trans ?_
  have := X.le_opNorm (stdOrthonormalBasis ℂ Q j)
  rw [OrthonormalBasis.norm_eq_one, mul_one] at this
  rwa [OrthonormalBasis.norm_eq_one, one_mul]

omit [CompleteSpace Q] in
/-- Each quantity is a sum of steps. -/
theorem all_steps (X : Q →L[ℂ] Q) : X = ∑ j, step (stdOrthonormalBasis ℂ Q j) (X (stdOrthonormalBasis ℂ Q j)) := ContinuousLinearMap.ext fun v => by
  rw [ContinuousLinearMap.sum_apply]
  conv_lhs => rw [← OrthonormalBasis.sum_repr (stdOrthonormalBasis ℂ Q) v, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [step_at, map_smul, OrthonormalBasis.repr_apply_apply]

omit [CompleteSpace Q] in
/-- Two rules for means that agree on all steps are the same. -/
theorem same_means {ω ω' : (Q →L[ℂ] Q) →ₗ[ℂ] ℂ} (h : ∀ u v, ω (step u v) = ω' (step u v)) (X : Q →L[ℂ] Q) : ω X = ω' X := by
  rw [all_steps X, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => h _ _

omit [CompleteSpace Q] in
/-- Each rule for means belongs to an operator. -/
theorem density (ω : (Q →L[ℂ] Q) →ₗ[ℂ] ℂ) : ∃ Y : Q →L[ℂ] Q, ∀ u v, ⟪u, Y v⟫_ℂ = ω (step u v) := by
  have add : ∀ u v v' : Q, step u (v + v') = step u v + step u v' := fun u v v' => ContinuousLinearMap.ext fun x => by
    rw [ContinuousLinearMap.add_apply, step_at, step_at, step_at, smul_add]
  have mul : ∀ (c : ℂ) (u v : Q), step u (c • v) = c • step u v := fun c u v => ContinuousLinearMap.ext fun x => by
    rw [ContinuousLinearMap.smul_apply, step_at, step_at, smul_comm]
  let b := stdOrthonormalBasis ℂ Q
  let Y : Q →ₗ[ℂ] Q :=
    { toFun := fun v => ∑ j, ω (step (b j) v) • b j
      map_add' := fun v v' => by simp only [add, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp only [mul, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨LinearMap.toContinuousLinearMap Y, fun u v => ?_⟩
  have e : step u v = ∑ j, ⟪u, b j⟫_ℂ • step (b j) v := ContinuousLinearMap.ext fun x => by
    rw [ContinuousLinearMap.sum_apply, step_at, ← OrthonormalBasis.sum_inner_mul_inner b u x, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [ContinuousLinearMap.smul_apply, step_at, smul_smul]
  show ⟪u, ∑ j, ω (step (b j) v) • b j⟫_ℂ = _
  rw [e, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, map_smul, smul_eq_mul, mul_comm]

/-- **If nothing moves, all levels have the same chance.** If the means of all changes by the `A i` and their reverses are zero, then each mean is the plain mean over all levels. -/
theorem even [Nontrivial Q] {A : ι → Q →L[ℂ] Q} (whole : Whole A) (ω : (Q →L[ℂ] Q) →ₗ[ℂ] ℂ) (rest : ∀ i B, ω (A i * B - B * A i) = 0) (rest' : ∀ i B, ω (adjoint (A i) * B - B * adjoint (A i)) = 0) (X : Q →L[ℂ] Q) : ω X = ω 1 * tr X / Module.finrank ℂ Q := by
  obtain ⟨Y, hY⟩ := density ω
  have com : ∀ C : Q →L[ℂ] Q, (∀ B, ω (C * B - B * C) = 0) → C * Y = Y * C := fun C h => ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => by
    have l : C * step u v = step u (C v) := ContinuousLinearMap.ext fun x => by rw [ContinuousLinearMap.mul_apply, step_at, step_at, map_smul]
    have r : step u v * C = step (adjoint C u) v := ContinuousLinearMap.ext fun x => by rw [ContinuousLinearMap.mul_apply, step_at, step_at, adjoint_inner_left]
    have := h (step u v)
    rw [l, r, map_sub, ← hY, ← hY, sub_eq_zero, adjoint_inner_left] at this
    exact this.symm
  obtain ⟨c, hc⟩ := whole Y fun i => ⟨com _ (rest i), com _ (rest' i)⟩
  have all : ∀ X, ω X = c * tr X := same_means (ω' := c • ((LinearMap.trace ℂ Q).comp (ContinuousLinearMap.coeLM ℂ))) fun u v => by
    show _ = c * tr (step u v)
    rw [← hY, hc, tr_step, ContinuousLinearMap.smul_apply, inner_smul_right, ContinuousLinearMap.one_apply]
  have d0 : (Module.finrank ℂ Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [all X, all 1, tr_one]
  field_simp

variable [Fintype ι]

/-- The sum of all changes, by the operators `A i` and by their reverses. -/
noncomputable def changes (A : ι → Q →L[ℂ] Q) : (ι → (Q →L[ℂ] Q) × (Q →L[ℂ] Q)) →ₗ[ℂ] (Q →L[ℂ] Q) where
  toFun B := ∑ i, (A i * (B i).1 - (B i).1 * A i) + ∑ i, (adjoint (A i) * (B i).2 - (B i).2 * adjoint (A i))
  map_add' B B' := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  map_smul' c B := by
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_mul_assoc, smul_sub, Finset.smul_sum, smul_add, RingHom.id_apply]

omit [FiniteDimensional ℂ Q] in
theorem changes_at (A : ι → Q →L[ℂ] Q) (B : ι → (Q →L[ℂ] Q) × (Q →L[ℂ] Q)) : changes A B = ∑ i, (A i * (B i).1 - (B i).1 * A i) + ∑ i, (adjoint (A i) * (B i).2 - (B i).2 * adjoint (A i)) := rfl

/-- Each quantity with the plain mean zero is a sum of changes. -/
theorem reached [Nontrivial Q] {A : ι → Q →L[ℂ] Q} (whole : Whole A) {X : Q →L[ℂ] Q} (X0 : tr X = 0) : ∃ B, changes A B = X := by
  classical
  by_contra no
  have out : X ∉ LinearMap.range (changes A) := no
  obtain ⟨φ, hφ, van⟩ := Submodule.exists_le_ker_of_notMem out
  have zero : ∀ B, φ (changes A B) = 0 := fun B => van ⟨B, rfl⟩
  refine hφ ?_
  rw [even whole φ (fun i B => ?_) (fun i B => ?_) X, X0, mul_zero, zero_div]
  · have := zero (Pi.single i (B, 0))
    rwa [show changes A (Pi.single i (B, 0)) = A i * B - B * A i from ?_] at this
    rw [changes_at, Finset.sum_eq_single i (fun j _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp), Finset.sum_eq_zero fun j _ => ?_]
    · simp
    · rcases eq_or_ne j i with rfl | ne
      · simp
      · simp [Pi.single_eq_of_ne ne]
  · have := zero (Pi.single i (0, B))
    rwa [show changes A (Pi.single i (0, B)) = adjoint (A i) * B - B * adjoint (A i) from ?_] at this
    rw [changes_at, add_comm, Finset.sum_eq_single i (fun j _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp), Finset.sum_eq_zero fun j _ => ?_]
    · simp
    · rcases eq_or_ne j i with rfl | ne
      · simp
      · simp [Pi.single_eq_of_ne ne]

/-- **Every quantity with the plain mean zero is a sum of changes**, and the parts are not larger than a fixed multiple of the quantity. -/
theorem all_changes [Nontrivial Q] {A : ι → Q →L[ℂ] Q} (whole : Whole A) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ X : Q →L[ℂ] Q, tr X = 0 → ∃ B B' : ι → Q →L[ℂ] Q, X = ∑ i, (A i * B i - B i * A i) + ∑ i, (adjoint (A i) * B' i - B' i * adjoint (A i)) ∧ ∀ i, ‖B i‖ ≤ κ * ‖X‖ ∧ ‖B' i‖ ≤ κ * ‖X‖ := by
  obtain ⟨L, hL⟩ := ((changes A).rangeRestrict).exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  let L' := LinearMap.toContinuousLinearMap L
  refine ⟨‖L'‖, norm_nonneg L', fun X X0 => ?_⟩
  let x : LinearMap.range (changes A) := ⟨X, reached whole X0⟩
  have e : changes A (L x) = X := congrArg Subtype.val (LinearMap.congr_fun hL x)
  have n : ‖L x‖ ≤ ‖L'‖ * ‖X‖ := L'.le_opNorm x
  exact ⟨fun i => (L x i).1, fun i => (L x i).2, e.symm, fun i => ⟨(norm_fst_le _).trans ((norm_le_pi_norm (L x) i).trans n), (norm_snd_le _).trans ((norm_le_pi_norm (L x) i).trans n)⟩⟩

/-- **If hardly anything moves, all levels have nearly the same chance.** If the means of all changes are at most `y`, then each mean is the plain mean over all levels, up to a fixed multiple of `y`. -/
theorem nearly_even [Nontrivial Q] {A : ι → Q →L[ℂ] Q} (whole : Whole A) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (ω : (Q →L[ℂ] Q) →ₗ[ℂ] ℂ) (y : ℝ), 0 ≤ y → (∀ i B, ‖ω (A i * B - B * A i)‖ ≤ y * ‖B‖) → (∀ i B, ‖ω (adjoint (A i) * B - B * adjoint (A i))‖ ≤ y * ‖B‖) →
    ∀ X, ‖ω X - ω 1 * tr X / Module.finrank ℂ Q‖ ≤ κ * y * ‖X‖ := by
  obtain ⟨κ, κ0, all⟩ := all_changes whole
  refine ⟨4 * Fintype.card ι * κ, by positivity, fun ω y y0 h h' X => ?_⟩
  have d0 : (0 : ℝ) < Module.finrank ℂ Q := Nat.cast_pos.mpr Module.finrank_pos
  have d1 : (Module.finrank ℂ Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  set Z := X - (tr X / Module.finrank ℂ Q) • (1 : Q →L[ℂ] Q) with hZ
  have Z0 : tr Z = 0 := by rw [hZ, tr_sub, tr_smul, tr_one, div_mul_cancel₀ _ d1, sub_self]
  have Zn : ‖Z‖ ≤ 2 * ‖X‖ := by
    have o : ‖(tr X / Module.finrank ℂ Q) • (1 : Q →L[ℂ] Q)‖ ≤ ‖X‖ := by
      rw [norm_smul, norm_one, mul_one, norm_div, Complex.norm_natCast, div_le_iff₀ d0, mul_comm]
      exact tr_le X
    linarith [norm_sub_le X ((tr X / Module.finrank ℂ Q) • (1 : Q →L[ℂ] Q))]
  have ωZ : ω Z = ω X - ω 1 * tr X / Module.finrank ℂ Q := by rw [hZ, map_sub, map_smul, smul_eq_mul]; ring
  obtain ⟨B, B', e, n⟩ := all Z Z0
  have one : ∀ {ζ : ℂ} {b : ℝ}, ‖ζ‖ ≤ y * b → b ≤ κ * ‖Z‖ → ‖ζ‖ ≤ y * (κ * (2 * ‖X‖)) := fun a b => a.trans (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left Zn κ0)) y0)
  rw [← ωZ, e, map_add, map_sum, map_sum]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_)
  refine (add_le_add (Finset.sum_le_sum fun i _ => one (h i (B i)) (n i).1) (Finset.sum_le_sum fun i _ => one (h' i (B' i)) (n i).2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Matter in light.** `h` is the energy of the matter, and `g i` is what the wave `i` does to it. If `h` and the `g i` leave no part of the matter alone and their changes have means of at most `y`, then all levels have nearly the same chance. -/
theorem in_light [Nontrivial Q] {h : Q →L[ℂ] Q} (self : adjoint h = h) {g : ι → Q →L[ℂ] Q} (whole : ∀ X : Q →L[ℂ] Q, h * X = X * h → (∀ i, g i * X = X * g i ∧ adjoint (g i) * X = X * adjoint (g i)) → ∃ c : ℂ, X = c • (1 : Q →L[ℂ] Q)) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (ω : (Q →L[ℂ] Q) →ₗ[ℂ] ℂ) (y : ℝ), 0 ≤ y → (∀ B, ‖ω (h * B - B * h)‖ ≤ y * ‖B‖) → (∀ i B, ‖ω (g i * B - B * g i)‖ ≤ y * ‖B‖) → (∀ i B, ‖ω (adjoint (g i) * B - B * adjoint (g i))‖ ≤ y * ‖B‖) →
      ∀ X, ‖ω X - ω 1 * tr X / Module.finrank ℂ Q‖ ≤ κ * y * ‖X‖ := by
  obtain ⟨κ, κ0, all⟩ := nearly_even (A := fun o : Option ι => o.elim h g) fun X com => whole X (com none).1 fun i => com (some i)
  refine ⟨κ, κ0, fun ω y y0 H G G' => all ω y y0 (fun o B => ?_) fun o B => ?_⟩
  · cases o with
    | none => exact H B
    | some i => exact G i B
  · cases o with
    | none => simpa only [Option.elim, self] using H B
    | some i => exact G' i B

omit [CompleteSpace Q] [Fintype ι] in
/-- **A state that is not the even mixture shows it.** `ρ` is the state of the matter. The quantity `ρ - 1 / d` has the plain mean zero, and in the state `ρ` its mean is `tr ρ² - 1 / d`. -/
theorem uneven_shows [Nontrivial Q] {ρ : Q →L[ℂ] Q} (one : tr ρ = 1) : tr (ρ - (Module.finrank ℂ Q : ℂ)⁻¹ • 1) = 0 ∧ tr (ρ * (ρ - (Module.finrank ℂ Q : ℂ)⁻¹ • 1)) = tr (ρ * ρ) - (Module.finrank ℂ Q : ℂ)⁻¹ := by
  have d1 : (Module.finrank ℂ Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  exact ⟨by rw [tr_sub, tr_smul, tr_one, one, inv_mul_cancel₀ d1, sub_self], by rw [mul_sub, mul_smul_comm, mul_one, tr_sub, tr_smul, one, mul_one]⟩

/-- **A state that is far from the even mixture has to move.** If the means of all changes in the state `ρ` are at most `y`, then `tr ρ²` is nearly `1 / d`, its smallest possible value. For a single pure state `tr ρ²` is one. -/
theorem purity [Nontrivial Q] {A : ι → Q →L[ℂ] Q} (whole : Whole A) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (ρ : Q →L[ℂ] Q) (y : ℝ), 0 ≤ y → tr ρ = 1 → (∀ i B, ‖tr (ρ * (A i * B - B * A i))‖ ≤ y * ‖B‖) → (∀ i B, ‖tr (ρ * (adjoint (A i) * B - B * adjoint (A i)))‖ ≤ y * ‖B‖) →
    ‖tr (ρ * ρ) - (Module.finrank ℂ Q : ℂ)⁻¹‖ ≤ κ * y * ‖ρ‖ := by
  obtain ⟨κ, κ0, all⟩ := nearly_even whole
  refine ⟨κ, κ0, fun ρ y y0 one h h' => ?_⟩
  let ω : (Q →L[ℂ] Q) →ₗ[ℂ] ℂ := { toFun := fun X => tr (ρ * X), map_add' := fun X Y => by rw [mul_add, tr_add], map_smul' := fun c X => by rw [mul_smul_comm, tr_smul]; rfl }
  have := all ω y y0 h h' ρ
  rwa [show ω 1 = 1 from (congrArg tr (mul_one ρ)).trans one, one, one_mul, one_div] at this

end whole

#print axioms tr_add
#print axioms tr_sub
#print axioms tr_smul
#print axioms tr_swap
#print axioms tr_one
#print axioms tr_sum
#print axioms tr_step
#print axioms tr_le
#print axioms all_steps
#print axioms same_means
#print axioms density
#print axioms even
#print axioms changes_at
#print axioms reached
#print axioms all_changes
#print axioms nearly_even
#print axioms in_light
#print axioms uneven_shows
#print axioms purity
end Evenmix
