import Anyroom
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul

/- **A body with a clock beside it.**

The body has the states `V`, the energy `H` and the movement `U`. The clock has `d` levels with the energies `0, ω, 2 ω, …, (d - 1) ω`. A state of both is a list of `d` states of the body, one for each level of the clock. The body and the clock do not act on each other.

**What is proved.**
* `joint H ω`, the energy of both, is self-adjoint (`joint_self`). `jointly U ω` is its movement: it is the identity at time zero (`jointly_zero`) and obeys Schrödinger's equation in the operator norm (`jointly_moves`).
* `set x` is the body in the state `x` and the clock with all levels equally strong. It is as long as `x` (`set_norm`), and it is linear and continuous in `x`, so slopes and continuity pass to it (`set_moves`, `set_cont`).
* A question `B` about the body, asked between the state `set x` at the time `t` and the state `set y` at the time `t'`, has the answer for the body alone times the number `shown d ω (t - t')` (`overlap`). This number depends only on the clock and on the difference of the times.
* The number is 1 for equal times (`shown_zero`), so at one time a question about the body is answered as if there were no clock (`unseen`). It is never larger than 1 (`shown_le`), and `shown_small` bounds it by the number of levels.
* For times that differ by at least `δ` and at most `M` there is one rate `ω` so that the number is as small as one wants for every clock with enough levels (`good_clock`).

**What is not shown.** The clock is ideal: it has evenly spaced levels, all equally strong, and nothing disturbs it. The number of levels that the proof gives grows without bound if `δ` or `ε` goes to zero, or if `M` grows. The clock repeats itself after the time `2 π / ω`, so nothing is said about times that differ by more than `M`. `H` is bounded. Only questions of the form `each (fun _ => B)`, which do not ask the clock, are treated. The file does not speak of black holes or of a state without time; it gives only the content and the overlap that theorems about them need. -/
namespace Clockbeside
open scoped InnerProductSpace
open ContinuousLinearMap OneTime

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}

/-- The states of a body and a clock with `d` levels: one state of the body for each level. -/
abbrev Both (d : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] := PiLp 2 (fun _ : Fin d => V)

/-- The maps of a Hilbert space into itself, as a space over the real numbers. -/
noncomputable abbrev over (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] : Module ℝ (W →L[ℂ] W) := inferInstance

theorem over_cont (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] : ContinuousSMul ℝ (W →L[ℂ] W) := inferInstance

/-- Lean does not find this by itself in the time it has. It is the same structure as for every other Hilbert space. -/
noncomputable instance real_maps : Module ℝ (Both d V →L[ℂ] Both d V) := over (Both d V)

instance real_maps_cont : ContinuousSMul ℝ (Both d V →L[ℂ] Both d V) := over_cont (Both d V)

section each

/-- At level `k` of the clock `f k` acts on the body. -/
noncomputable def each (f : Fin d → V →L[ℂ] V) : Both d V →L[ℂ] Both d V :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => V)).symm : (Fin d → V) →L[ℂ] Both d V) ∘L ContinuousLinearMap.pi fun k => f k ∘L PiLp.proj 2 (fun _ : Fin d => V) k

@[simp] theorem each_at (f : Fin d → V →L[ℂ] V) (x : Both d V) (k : Fin d) : each f x k = f k (x k) := rfl

/-- Two maps are the same if they do the same at each level. -/
theorem same {A B : Both d V →L[ℂ] Both d V} (h : ∀ x k, A x k = B x k) : A = B :=
  ContinuousLinearMap.ext fun x => PiLp.ext (h x)

theorem each_add (f g : Fin d → V →L[ℂ] V) : each (fun k => f k + g k) = each f + each g := same fun _ _ => rfl

theorem each_smul (c : ℂ) (f : Fin d → V →L[ℂ] V) : each (fun k => c • f k) = c • each f := same fun _ _ => rfl

theorem each_neg (f : Fin d → V →L[ℂ] V) : each (fun k => -f k) = -each f := same fun _ _ => rfl

theorem each_comp (f g : Fin d → V →L[ℂ] V) : each (fun k => f k ∘L g k) = each f ∘L each g := same fun _ _ => rfl

theorem each_id : each (fun _ : Fin d => ContinuousLinearMap.id ℂ V) = ContinuousLinearMap.id ℂ (Both d V) := same fun _ _ => rfl

/-- If each map is at most `C` large, so are all together. -/
theorem each_le {f : Fin d → V →L[ℂ] V} {C : ℝ} (C0 : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C) : ‖each f‖ ≤ C := by
  refine opNorm_le_bound _ C0 fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [each_at, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((f k).le_of_opNorm_le (h k) _) 2

/-- A question about the body alone is not larger with the clock beside it. -/
theorem each_norm (B : V →L[ℂ] V) : ‖each (fun _ : Fin d => B)‖ ≤ ‖B‖ := each_le (norm_nonneg _) fun _ => le_rfl

/-- The adjoint is taken at each level. -/
theorem each_adjoint [CompleteSpace V] (f : Fin d → V →L[ℂ] V) : adjoint (each f) = each fun k => adjoint (f k) := by
  refine ((eq_adjoint_iff _ _).mpr fun x y => ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => adjoint_inner_left _ _ _

/-- The body at level `k` alone. -/
noncomputable def put (k : Fin d) : V →L[ℂ] Both d V :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => V)).symm : (Fin d → V) →L[ℂ] Both d V) ∘L ContinuousLinearMap.single ℂ (fun _ : Fin d => V) k

theorem each_sum (f : Fin d → V →L[ℂ] V) : each f = ∑ k, put k ∘L (f k ∘L PiLp.proj 2 (fun _ : Fin d => V) k) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have e : each f x = (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => V)).symm (fun k => f k (x k)) := rfl
  rw [e, ← Finset.univ_sum_single (fun k => f k (x k)), map_sum, sum_apply]
  rfl

/-- A sum of maps, each with fixed maps before and after it, has a slope if each map has. -/
theorem sum_moves {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (p : Fin d → V →L[ℂ] W) (q : Fin d → W →L[ℂ] V) {f : ℝ → Fin d → V →L[ℂ] V} {f' : Fin d → V →L[ℂ] V} {t : ℝ} (h : ∀ k, HasDerivAt (fun t => f t k) (f' k) t) :
    HasDerivAt (fun t => ∑ k, p k ∘L (f t k ∘L q k)) (∑ k, p k ∘L (f' k ∘L q k)) t := by
  refine HasDerivAt.fun_sum fun k _ => ?_
  let L : (V →L[ℂ] V) →L[ℂ] (W →L[ℂ] W) := compL ℂ W V W (p k) ∘L (compL ℂ W V V).flip (q k)
  exact ((L.hasFDerivAt (x := f t k)).restrictScalars ℝ).comp_hasDerivAt t (h k)

/-- If each map has a slope in the operator norm, so have all together. -/
theorem each_moves {f : ℝ → Fin d → V →L[ℂ] V} {f' : Fin d → V →L[ℂ] V} {t : ℝ} (h : ∀ k, HasDerivAt (fun t => f t k) (f' k) t) : HasDerivAt (fun t => each (f t)) (each f') t := by
  have e : (fun t => each (f t)) = fun t => ∑ k, put k ∘L (f t k ∘L PiLp.proj 2 (fun _ : Fin d => V) k) := funext fun t => each_sum (f t)
  rw [e, each_sum f']
  exact sum_moves _ _ h

end each

section law

/-- The energy of the body and of a clock with the levels `0, ω, …, (d - 1) ω`. They do not act on each other. -/
noncomputable def joint (d : ℕ) (H : V →L[ℂ] V) (ω : ℝ) : Both d V →L[ℂ] Both d V :=
  each fun k : Fin d => H + ((ω * (k : ℕ) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V

/-- The movement of the body and of the clock. -/
noncomputable def jointly (d : ℕ) (U : ℝ → V →L[ℂ] V) (ω t : ℝ) : Both d V →L[ℂ] Both d V :=
  each fun k : Fin d => turn (-(ω * (k : ℕ) * t)) • U t

theorem turn_zero : turn 0 = 1 := by simp [turn]

/-- **The energy of body and clock is self-adjoint**, if the energy of the body is. -/
theorem joint_self [CompleteSpace V] {H : V →L[ℂ] V} (self : adjoint H = H) (ω : ℝ) : adjoint (joint d H ω) = joint d H ω := by
  rw [joint, each_adjoint]
  congr 1
  funext k
  rw [map_add, self, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal, adjoint_id]

/-- At time zero nothing has moved. -/
theorem jointly_zero {U : ℝ → V →L[ℂ] V} (start : U 0 = ContinuousLinearMap.id ℂ V) (ω : ℝ) : jointly d U ω 0 = ContinuousLinearMap.id ℂ (Both d V) := by
  rw [jointly, ← each_id]
  congr 1
  funext k
  rw [mul_zero, neg_zero, turn_zero, one_smul, start]

/-- At one level of the clock the body obeys Schrödinger's equation with the energy of the level added. -/
theorem level_moves {H : V →L[ℂ] V} {U : ℝ → V →L[ℂ] V} {t : ℝ} (moves : HasDerivAt U (-(Complex.I • (H ∘L U t))) t) (a : ℝ) :
    HasDerivAt (fun t => turn (-(a * t)) • U t) (-(Complex.I • ((H + (a : ℂ) • ContinuousLinearMap.id ℂ V) ∘L (turn (-(a * t)) • U t)))) t := by
  have b := Anyroom.turn_moves (-a) t
  simp only [neg_mul] at b
  refine (b.smul moves).congr_deriv ?_
  ext v
  simp only [add_apply, neg_apply, smul_apply, comp_apply, id_apply, map_smul]
  push_cast
  module

/-- **Body and clock obey Schrödinger's equation** with the energy `joint d H ω`, in the operator norm. -/
theorem jointly_moves {H : V →L[ℂ] V} {U : ℝ → V →L[ℂ] V} (moves : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) (ω t : ℝ) :
    HasDerivAt (jointly d U ω) (-(Complex.I • (joint d H ω ∘L jointly d U ω t))) t := by
  have h := each_moves fun k : Fin d => level_moves (moves t) (ω * (k : ℕ))
  rw [each_neg, each_smul, each_comp] at h
  exact h

end law

section overlap

/-- The body in the state `x` and the clock with all levels equally strong. -/
noncomputable def set (d : ℕ) : V →L[ℂ] Both d V :=
  ((1 / √d : ℝ) : ℂ) • (((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => V)).symm : (Fin d → V) →L[ℂ] Both d V) ∘L ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ V)

@[simp] theorem set_at (x : V) (k : Fin d) : set d x k = ((1 / √d : ℝ) : ℂ) • x := rfl

/-- The state of body and clock is as long as the state of the body. -/
theorem set_norm (d0 : 0 < d) (x : V) : ‖set d x‖ = ‖x‖ := by
  have p : (0 : ℝ) < d := Nat.cast_pos.mpr d0
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [set_at, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, one_pow, Real.sq_sqrt p.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- If the state of the body has a slope, so has the state of body and clock. -/
theorem set_moves {x : ℝ → V} {x' : V} {s : ℝ} (h : HasDerivAt x x' s) : HasDerivAt (fun s => set d (x s)) (set d x') s :=
  ((set (V := V) d).hasFDerivAt (x := x s)).restrictScalars ℝ |>.comp_hasDerivAt s h

/-- If the state of the body is continuous, so is the state of body and clock. -/
theorem set_cont {X : Type*} [TopologicalSpace X] {x : X → V} (h : Continuous x) : Continuous fun s => set d (x s) :=
  (set d).continuous.comp h

/-- The overlap of the clock with itself when the two times differ by `τ`. -/
noncomputable def shown (d : ℕ) (ω τ : ℝ) : ℂ := (∑ k : Fin d, turn (ω * (k : ℕ) * τ)) / d

/-- **A question about the body at two times is answered as for the body alone, times the overlap of the clock with itself.** -/
theorem overlap (U : ℝ → V →L[ℂ] V) (B : V →L[ℂ] V) (ω t t' : ℝ) (x y : V) :
    ⟪jointly d U ω t (set d x), each (fun _ => B) (jointly d U ω t' (set d y))⟫_ℂ = shown d ω (t - t') * ⟪U t x, B (U t' y)⟫_ℂ := by
  have s : ((1 / √d : ℝ) : ℂ) * ((1 / √d : ℝ) : ℂ) = 1 / d := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    push_cast
    ring
  rw [PiLp.inner_apply, shown, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : turn (ω * (k : ℕ) * (t - t')) = turn (-(ω * (k : ℕ) * t')) * turn (ω * (k : ℕ) * t) := by
    rw [← turn_add]
    congr 1
    ring
  simp only [jointly, each_at, set_at, smul_apply, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Anyroom.turn_conj, neg_neg]
  rw [e, div_eq_mul_one_div (_ * _) (d : ℂ), ← s]
  ring

/-- For equal times the clock agrees with itself. -/
theorem shown_zero (d0 : 0 < d) (ω : ℝ) : shown d ω 0 = 1 := by
  have p : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d0.ne'
  simp [shown, turn_zero, p]

/-- The overlap of the clock with itself is at most 1. -/
theorem shown_le (d : ℕ) (ω τ : ℝ) : ‖shown d ω τ‖ ≤ 1 := by
  rw [shown, norm_div, Complex.norm_natCast]
  refine div_le_one_of_le₀ ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg d)
  simp [turn_norm]

/-- The more levels the clock has, the smaller is the overlap at two times that it can tell apart. -/
theorem shown_small (d : ℕ) {ω τ : ℝ} (apart : turn (ω * τ) ≠ 1) : ‖shown d ω τ‖ ≤ 2 / (d * ‖turn (ω * τ) - 1‖) := by
  have e : ∑ k : Fin d, turn (ω * (k : ℕ) * τ) = (turn (ω * τ) ^ d - 1) / (turn (ω * τ) - 1) := by
    rw [← geom_sum_eq apart, ← Fin.sum_univ_eq_sum_range (fun k => turn (ω * τ) ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [turn, turn, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have b : ‖turn (ω * τ) ^ d - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, turn_norm, one_pow, norm_one]
    norm_num
  rw [shown, e, norm_div, norm_div, Complex.norm_natCast, div_div, mul_comm ‖_‖ (d : ℝ)]
  have n : 0 ≤ (d : ℝ) * ‖turn (ω * τ) - 1‖ := mul_nonneg (Nat.cast_nonneg d) (norm_nonneg _)
  exact div_le_div_of_nonneg_right b n

/-- **At one time a question about the body is answered as if there were no clock.** -/
theorem unseen (d0 : 0 < d) (U : ℝ → V →L[ℂ] V) (B : V →L[ℂ] V) (ω t : ℝ) (x : V) :
    ⟪jointly d U ω t (set d x), each (fun _ => B) (jointly d U ω t (set d x))⟫_ℂ = ⟪U t x, B (U t x)⟫_ℂ := by
  rw [overlap, sub_self, shown_zero d0, one_mul]

/-- A turn by a small angle moves the hand by at least a fixed part of the angle. -/
theorem turn_far {θ : ℝ} (small : |θ| ≤ 1) : 2 / Real.pi * |θ| ≤ ‖turn θ - 1‖ := by
  have a : 2 / Real.pi * |θ| ≤ Real.sin |θ| := Real.mul_le_sin (abs_nonneg θ) (small.trans (by linarith [Real.two_le_pi]))
  have b : (turn θ - 1).im = Real.sin θ := by simp [turn, Complex.exp_ofReal_mul_I_im]
  have c : Real.sin |θ| ≤ |Real.sin θ| := by
    rcases abs_cases θ with h | h
    · rw [h.1]; exact le_abs_self _
    · rw [h.1, Real.sin_neg]; exact neg_le_abs _
  exact (a.trans c).trans (b ▸ Complex.abs_im_le_norm _)

/-- **A good clock.** For all times that differ by at least `δ` and at most `M`, one rate `ω` makes the overlap of the clock with itself as small as one wants, for every clock with enough levels. -/
theorem good_clock {δ M ε : ℝ} (δ0 : 0 < δ) (hM : δ ≤ M) (ε0 : 0 < ε) : ∃ ω > 0, ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d ≥ d₀, ∀ τ : ℝ, δ ≤ |τ| → |τ| ≤ M → ‖shown d ω τ‖ ≤ ε := by
  have M0 : 0 < M := δ0.trans_le hM
  have m0 : 0 < 2 / Real.pi * (δ / M) := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / (ε * (2 / Real.pi * (δ / M))))
  refine ⟨1 / M, by positivity, n + 1, n.succ_pos, fun d hd τ h1 h2 => ?_⟩
  have size : |1 / M * τ| = |τ| / M := by rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / M)]; ring
  have far : 2 / Real.pi * (δ / M) ≤ ‖turn (1 / M * τ) - 1‖ := by
    refine le_trans ?_ (turn_far (θ := 1 / M * τ) (by rw [size]; exact (div_le_one M0).mpr h2))
    rw [size]
    gcongr
  have apart : turn (1 / M * τ) ≠ 1 := fun h => by
    rw [h, sub_self, norm_zero] at far
    linarith
  have hd' : (n : ℝ) ≤ d := by exact_mod_cast (Nat.le_succ n).trans hd
  have d0 : (0 : ℝ) < d := by exact_mod_cast n.succ_pos.trans_le hd
  refine (shown_small d apart).trans ?_
  calc 2 / (d * ‖turn (1 / M * τ) - 1‖) ≤ 2 / (d * (2 / Real.pi * (δ / M))) := by gcongr
    _ ≤ ε := by
      have q := (div_le_iff₀ (mul_pos ε0 m0)).mp (hn.trans hd')
      rw [div_le_iff₀ (mul_pos d0 m0)]
      linarith

end overlap

#print axioms over_cont
#print axioms each_at
#print axioms same
#print axioms each_add
#print axioms each_smul
#print axioms each_neg
#print axioms each_comp
#print axioms each_id
#print axioms each_le
#print axioms each_norm
#print axioms each_adjoint
#print axioms each_sum
#print axioms sum_moves
#print axioms each_moves
#print axioms turn_zero
#print axioms joint_self
#print axioms jointly_zero
#print axioms level_moves
#print axioms jointly_moves
#print axioms set_at
#print axioms set_norm
#print axioms set_moves
#print axioms set_cont
#print axioms overlap
#print axioms shown_zero
#print axioms shown_le
#print axioms shown_small
#print axioms unseen
#print axioms turn_far
#print axioms good_clock
end Clockbeside
