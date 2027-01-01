import Routes
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/- When does the route matter? It cannot matter if the clock does not act on the rest. If it does, it can. -/
namespace Agrees
open Carried Lawful Averaged Always Routes NormedSpace
open scoped InnerProductSpace

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] {h k : S →L[ℂ] S}

/-- If the commutator of two energies commutes with one of them, it is zero. A number is such a commutator. -/
theorem settled (skew : ∀ u v, ⟪h u, v⟫_ℂ = -⟪u, h v⟫_ℂ) {w : S →L[ℂ] S} (hw : k * h - h * k = w) (com : w * h = h * w) : w = 0 := by
  have ex : ∀ s : ℝ, w * exp ℝ (s • h) = exp ℝ (s • h) * w := fun s => (((show Commute w h from com).smul_right s).exp_right ℝ).eq
  have i : ∀ s : ℝ, exp ℝ (-s • h) * exp ℝ (s • h) = 1 := fun s => ContinuousLinearMap.ext fun u => by
    rw [ContinuousLinearMap.mul_apply, ← flow_add, neg_add_cancel, zero_smul, exp_zero]
  -- Seen from the moving rest, `k` would grow without limit.
  let f : ℝ → S →L[ℂ] S := fun s => exp ℝ (-s • h) * (k * exp ℝ (s • h)) - s • w
  have d : ∀ s, HasDerivAt f 0 s := fun s => by
    have a : HasDerivAt (fun r : ℝ => exp ℝ (r • h)) (h * exp ℝ (s • h)) s := hasDerivAt_exp_smul_const' h s
    have b : HasDerivAt (fun r : ℝ => exp ℝ (-r • h)) (-(exp ℝ (-s • h) * h)) s := by
      have := (hasDerivAt_exp_smul_const h (0 - s)).comp_const_sub 0 s
      simpa only [zero_sub] using this
    refine ((b.mul (a.const_mul k)).sub ((hasDerivAt_id s).smul_const w)).congr_deriv ?_
    calc -(exp ℝ (-s • h) * h) * (k * exp ℝ (s • h)) + exp ℝ (-s • h) * (k * (h * exp ℝ (s • h))) - (1 : ℝ) • w
        = exp ℝ (-s • h) * ((k * h - h * k) * exp ℝ (s • h)) - (1 : ℝ) • w := by noncomm_ring
      _ = 0 := by rw [hw, ex, ← mul_assoc, i, one_mul, one_smul, sub_self]
  have c : ∀ s : ℝ, s • w = exp ℝ (-s • h) * (k * exp ℝ (s • h)) - k := fun s => by
    have := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) s 0
    simp only [f, neg_zero, zero_smul, exp_zero, one_mul, mul_one, sub_zero] at this
    rw [sub_eq_iff_eq_add.mp this]; abel
  have bound : ∀ s : ℝ, |s| * ‖w‖ ≤ 2 * ‖k‖ := fun s => by
    calc |s| * ‖w‖ = ‖s • w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖exp ℝ (-s • h)‖ * (‖k‖ * ‖exp ℝ (s • h)‖) + ‖k‖ := by
        rw [c]; exact (norm_sub_le _ _).trans (add_le_add_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))) _)
      _ ≤ 1 * (‖k‖ * 1) + ‖k‖ := by gcongr <;> exact short skew _
      _ = _ := by ring
  by_contra n
  have p : 0 < ‖w‖ := norm_pos_iff.mpr n
  have := bound ((2 * ‖k‖ + 1) / ‖w‖)
  rw [abs_of_pos (by positivity), div_mul_cancel₀ _ p.ne'] at this
  linarith

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {E : ℝ → ℝ → J →ₗ[ℂ] J} {V W : ℝ → J →ₗᵢ[ℂ] J} {c : S →ₗᵢ[ℂ] J} {K L : S → J}

/-- If the clock does not act on the rest, the route does not matter. For such a clock the parts of the change that leave the reading are changes of the clock alone, so that they tell nothing about the rest: their
    products are those of the states of the rest, times a number. Then all routes give the same comparison. -/
theorem free (T : Two E V W c K L h k) {z : ℂ} (hz : ∀ u v, ⟪K u - c (h u), L v - c (k v)⟫_ℂ = z * ⟪u, v⟫_ℂ) (s t : ℝ) (u : S) : left V W c h k s t u = right V W c h k s t u := by
  have e : h * k - k * h = (z - starRingEnd ℂ z) • 1 := ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => by
    have a : ⟪L u - c (k u), K v - c (h v)⟫_ℂ = starRingEnd ℂ z * ⟪u, v⟫_ℂ := by rw [← inner_conj_symm, hz, map_mul, inner_conj_symm]
    rw [curve T, hz, a, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right]; ring
  have o := settled (h := k) (k := h) T.skewW e (by rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one])
  rw [o, sub_eq_zero] at e
  exact agree.mpr e s t u

omit [CompleteSpace S] in
/-- The rate at which the question itself changes: it is the part of the change that leaves the reading. -/
theorem leaves {E : ℝ → J →ₗ[ℂ] J} {V : ℝ → J →ₗᵢ[ℂ] J} (q : Asks E) (m : Moves E V) (cont : ∀ z, Continuous fun s => V s z) (yes : ∀ u, E 0 (c u) = c u) (rate : ∀ u, HasDerivAt (fun s => V s (c u)) (K u) 0)
    (mean : ∀ u, E 0 (K u) = c (h u)) (u : S) : HasDerivAt (fun s => E s (c u)) (K u - c (h u)) 0 := by
  let F : J →ₗ[ℂ] J := E 0
  have bd : ∀ x, ‖F x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    by_cases z : ‖F x‖ = 0
    · rw [z]; exact norm_nonneg _
    have : ‖F x‖ * ‖F x‖ ≤ ‖F x‖ * ‖x‖ := by
      calc ‖F x‖ * ‖F x‖ = ‖⟪F x, F x⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
        _ = ‖⟪F x, x⟫_ℂ‖ := by rw [← q.both 0 (E 0 x) x, q.twice]
        _ ≤ _ := norm_inner_le_norm _ _
    exact le_of_mul_le_mul_left this (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
  let G : J →L[ℂ] J := F.mkContinuous 1 bd
  have a : HasDerivAt (fun s => V (-s) (c u)) (-K u) 0 := by
    have := (show HasDerivAt (fun s => V s (c u)) (K u) (-0) by rw [neg_zero]; exact rate u).scomp (0 : ℝ) (hasDerivAt_neg 0)
    rwa [neg_one_smul] at this
  have b : HasDerivAt (fun s => G (V (-s) (c u))) (G (-K u)) 0 := (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 a
  have e : ∀ x, G x = E 0 x := fun _ => rfl
  have d := product (V := V) (y := K u) b (by simp only [neg_zero, m.none, e, yes]; exact rate u) cont
  rw [m.none, e, map_neg, mean, ← sub_eq_add_neg] at d
  refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show E s (c u) = V s (E 0 (V (-s) (c u)))
  rw [m.shift, zero_add, ← m.add, add_neg_cancel, m.none]

/-- **If the clock does not act on the rest, the route does not matter**, in the terms of `Built`: a loop from the reading `(0, 0)` over two other readings gives back a number. -/
theorem loops (T : Two E V W c K L h k) (contV : ∀ z, Continuous fun s => V s z) (contW : ∀ z, Continuous fun s => W s z) (num : ∀ s t, ∃ l : ℂ, ∀ u v, ⟪E s 0 (c u), E 0 t (c v)⟫_ℂ = l * ⟪u, v⟫_ℂ) (s t : ℝ) (u : S) :
    left V W c h k s t u = right V W c h k s t u := by
  by_cases o : ∀ u : S, u = 0
  · rw [o u]; simp [left, right]
  push_neg at o
  obtain ⟨u₀, hu₀⟩ := o
  have n0 : ⟪u₀, u₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu₀
  have asksV : Asks fun s => E s 0 := ⟨fun s x => (T.asks s).twice 0 x, fun s x y => (T.asks s).both 0 x y⟩
  have dV := leaves asksV (T.first 0) contV T.yes T.rateV T.meanV
  have dW := leaves (T.asks 0) (T.second 0) contW T.yes T.rateW T.meanW
  choose l hl using num
  have l' : ∀ s t u v, ⟪E s 0 (c u), E 0 t (c v)⟫_ℂ = ⟪E s 0 (c u₀), E 0 t (c u₀)⟫_ℂ * (⟪u, v⟫_ℂ / ⟪u₀, u₀⟫_ℂ) := fun s t u v => by rw [hl, hl]; field_simp
  have one : ∀ t u v, ⟪K u - c (h u), E 0 t (c v)⟫_ℂ = ⟪K u₀ - c (h u₀), E 0 t (c u₀)⟫_ℂ * (⟪u, v⟫_ℂ / ⟪u₀, u₀⟫_ℂ) := fun t u v => by
    have a := (dV u).inner ℂ (hasDerivAt_const (0 : ℝ) (E 0 t (c v)))
    have b := ((dV u₀).inner ℂ (hasDerivAt_const (0 : ℝ) (E 0 t (c u₀)))).mul_const (⟪u, v⟫_ℂ / ⟪u₀, u₀⟫_ℂ)
    simp only [inner_zero_right, zero_add] at a b
    exact a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => l' s t u v))
  refine free T (z := ⟪K u₀ - c (h u₀), L u₀ - c (k u₀)⟫_ℂ / ⟪u₀, u₀⟫_ℂ) (fun u v => ?_) s t u
  have a := (hasDerivAt_const (0 : ℝ) (K u - c (h u))).inner ℂ (dW v)
  have b := ((hasDerivAt_const (0 : ℝ) (K u₀ - c (h u₀))).inner ℂ (dW u₀)).mul_const (⟪u, v⟫_ℂ / ⟪u₀, u₀⟫_ℂ)
  simp only [inner_zero_left, add_zero] at a b
  rw [a.unique (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => one t u v))]
  ring

/-- **If the clock acts on the rest, the route can matter.** Two energies of a universe with three states commute. For the question that says yes to the first two states, the averaged energies do not commute. -/
theorem happens : ∃ X Y : Matrix (Fin 3) (Fin 3) ℤ, X.transpose = X ∧ Y.transpose = Y ∧ X * Y = Y * X ∧
    X.submatrix Fin.castSucc Fin.castSucc * Y.submatrix Fin.castSucc Fin.castSucc ≠ Y.submatrix Fin.castSucc Fin.castSucc * X.submatrix Fin.castSucc Fin.castSucc :=
  ⟨!![1, 2, 2; 2, 4, 4; 2, 4, 4], !![4, 2, -4; 2, 1, -2; -4, -2, 4], by decide, by decide, by decide, by decide⟩

#print axioms settled
#print axioms free
#print axioms leaves
#print axioms loops
#print axioms happens
end Agrees
