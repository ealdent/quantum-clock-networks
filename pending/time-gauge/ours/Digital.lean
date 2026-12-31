import Realclocks
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/- **A universe with digital clocks.** Every clock has a dial with `n` marks and jumps from one mark to the next. The clocks need not show the same: clock `i` is ahead by `z i` marks, with `z i` at most `r`. The law jumps as well. This universe meets all conditions of `Realclocks.time`, so they can be met, and they can be met by clocks that are not perfect. -/
namespace Digital
open scoped InnerProductSpace ComplexConjugate
open OneTime Instants ContinuousLinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- The states of the clocks. A basis state says at which mark each clock stands. -/
abbrev Dials (ι : Type*) (n : ℕ) := EuclideanSpace ℂ (ι → ZMod n)

/-- The operator that multiplies the amplitude of each basis state by a number. -/
noncomputable def times (g : (ι → ZMod n) → ℂ) : Dials ι n →L[ℂ] Dials ι n :=
  LinearMap.toContinuousLinearMap { toFun := fun f => WithLp.toLp 2 fun x => g x * f x, map_add' := fun f h => by ext x; simp [mul_add], map_smul' := fun c f => by ext x; simp [mul_left_comm] }

theorem times_apply (g : (ι → ZMod n) → ℂ) (f : Dials ι n) (x : ι → ZMod n) : times g f x = g x * f x := rfl

theorem times_star (g : (ι → ZMod n) → ℂ) : adjoint (times g) = times fun x => conj (g x) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f h => ?_).symm
  simp only [PiLp.inner_apply, times_apply, RCLike.inner_apply, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem times_small {g : (ι → ZMod n) → ℂ} (h : ∀ x, ‖g x‖ ≤ 1) : ‖times g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  rw [times_apply, norm_mul]
  have := h x
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) this

/-- All clocks go on by `k` marks. -/
noncomputable def jump (k : ℕ) : Dials ι n ≃ₗᵢ[ℂ] Dials ι n := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.addRight fun _ => (k : ZMod n))

theorem jump_apply (k : ℕ) (f : Dials ι n) (x : ι → ZMod n) : jump k f x = f (x - fun _ => (k : ZMod n)) := by
  have : (x - fun _ => (k : ZMod n)) = x + -fun _ => (k : ZMod n) := sub_eq_add_neg _ _
  rw [this]
  simp [jump, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

theorem jump_back (k : ℕ) (f : Dials ι n) (x : ι → ZMod n) : (jump k).symm f x = f (x + fun _ => (k : ZMod n)) := by
  rw [← (jump k).apply_symm_apply f, jump_apply, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_right]

/-- The hand of clock `i`: the angle of the mark at which it stands. -/
noncomputable def dial (i : ι) : Dials ι n →L[ℂ] Dials ι n := times fun x => mark n ^ (x i).val

/-- How often the clocks have jumped until the time `t`, if they jump `n` times between `0` and `T`. -/
noncomputable def jumps (n : ℕ) (T t : ℝ) : ℕ := ⌊n * t / T⌋₊

/-- The state at the start: clock `i` stands at the mark `z i`. -/
noncomputable def start (z : ι → ℕ) : Dials ι n := EuclideanSpace.single (fun i => (z i : ZMod n)) 1

theorem mark_val (k : ℕ) : mark n ^ ((k : ZMod n)).val = mark n ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, (mark_prim (NeZero.ne n)).pow_eq_one, one_pow, mul_one]

theorem turn_near (α β : ℝ) : ‖turn α - turn β‖ ≤ |α - β| := by
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, turn_norm, turn_norm]
  have : turn α * conj (turn β) = Complex.exp ((α - β : ℝ) * Complex.I) := by
    rw [turn, turn, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [this, Complex.exp_ofReal_mul_I_re]
  linarith [Real.one_sub_sq_div_two_le_cos (x := α - β)]

/-- The law of this universe. -/
noncomputable def law (n : ℕ) [NeZero n] (T t : ℝ) : Dials ι n ≃ₗᵢ[ℂ] Dials ι n := jump (jumps n T t)

theorem dial_small (i : ι) : ‖dial (n := n) i‖ ≤ 1 := times_small fun x => by rw [norm_pow, mark_norm, one_pow]

theorem dial_reading (i j : ι) : dial (n := n) i * adjoint (dial (n := n) j) = adjoint (dial (n := n) j) * dial (n := n) i := by
  rw [dial, dial, times_star]
  ext f x
  simp only [ContinuousLinearMap.mul_apply, times_apply]
  ring

theorem dial_quiet (T s t : ℝ) (i j : ι) (f : Dials ι n) :
    (law n T s).symm (dial i (law n T s ((law n T t).symm (dial j (law n T t f))))) = (law n T t).symm (dial j (law n T t ((law n T s).symm (dial i (law n T s f))))) := by
  ext x
  simp only [law, jump_back, jump_apply, dial, times_apply]
  have e : ∀ a b : ι → ZMod n, f (x + a - a + b - b) = f (x + b - b + a - a) := fun a b => by
    have : x + a - a + b - b = x + b - b + a - a := by simp only [add_sub_cancel_right]
    rw [this]
  have h : ∀ a b : ι → ZMod n, x + a - a + b = x + b := fun a b => by rw [add_sub_cancel_right]
  rw [e, h, h]
  ring

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
theorem start_place (z : ι → ℕ) (k : ℕ) (x : ι → ZMod n) : (x - fun _ => (k : ZMod n)) = (fun i => (z i : ZMod n)) ↔ x = fun i => ((z i + k : ℕ) : ZMod n) := by
  rw [sub_eq_iff_eq_add]
  constructor
  · intro h; rw [h]; funext i; simp
  · intro h; rw [h]; funext i; simp

theorem start_one (z : ι → ℕ) : ‖start (n := n) z‖ = 1 := by simp [start]

/-- Until the time `t` clock `i` has come to the mark `z i` plus the number of jumps. -/
theorem dial_start (z : ι → ℕ) (T t : ℝ) (i : ι) : dial i (law n T t (start z)) = turn (2 * Real.pi * (z i + jumps n T t : ℕ) / n) • law n T t (start z) := by
  ext x
  rw [dial, times_apply, PiLp.smul_apply, law, jump_apply, start, EuclideanSpace.single_apply, smul_eq_mul]
  split_ifs with q
  · rw [(start_place z _ x).mp q, mark_val, mark_turn]
  · simp

theorem dial_shows {T : ℝ} (hT : 0 < T) (z : ι → ℕ) {r : ℕ} (hz : ∀ i, z i ≤ r) {t : ℝ} (t0 : 0 ≤ t) (i : ι) :
    ‖dial i (law n T t (start z)) - turn (2 * Real.pi / T * t) • law n T t (start z)‖ ≤ 2 * Real.pi * (r + 1) / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [dial_start, ← sub_smul, norm_smul, LinearIsometryEquiv.norm_map, start_one, mul_one]
  refine (turn_near _ _).trans ?_
  have a0 : 0 ≤ n * t / T := by positivity
  have a1 : (jumps n T t : ℝ) ≤ n * t / T := Nat.floor_le a0
  have a2 : n * t / T < jumps n T t + 1 := Nat.lt_floor_add_one _
  have z1 : (z i : ℝ) ≤ r := by exact_mod_cast hz i
  have z0 : (0 : ℝ) ≤ z i := Nat.cast_nonneg _
  have g : 2 * Real.pi * (z i + jumps n T t : ℕ) / n - 2 * Real.pi / T * t = 2 * Real.pi / n * (z i + jumps n T t - n * t / T) := by
    push_cast
    field_simp
  rw [g, abs_mul, abs_of_pos (by positivity), show 2 * Real.pi * (r + 1) / n = 2 * Real.pi / n * (r + 1) by ring]
  gcongr
  rw [abs_le]
  constructor <;> linarith

/-- **Digital clocks that differ from each other are good clocks**, with the error `δ = 2 π (r + 1) / n`. So everything that `Realclocks.time` says holds for them, as long as `4 (K - 1) δ < 1`. -/
theorem good {T : ℝ} (hT : 0 < T) (z : ι → ℕ) {r : ℕ} (hz : ∀ i, z i ≤ r) :
    Realclocks.Good (fun i t => (((law (ι := ι) n T t).symm.toContinuousLinearEquiv : Dials ι n ≃L[ℂ] Dials ι n) : Dials ι n →L[ℂ] Dials ι n) ∘L dial i ∘L (((law (ι := ι) n T t).toContinuousLinearEquiv : Dials ι n ≃L[ℂ] Dials ι n) : Dials ι n →L[ℂ] Dials ι n)) (start z) T (2 * Real.pi / T) (2 * Real.pi * (r + 1) / n) :=
  Realclocks.lawful (start_one z) dial_small dial_reading (fun s t _ _ _ _ i j f => dial_quiet T s t i j f) (fun _ t0 _ i => dial_shows hT z hz t0 i) (by positivity) ⟨1, by field_simp; simp⟩

/-- **The conditions can be met with as many moments as one likes.** For each number of clocks, each difference `r` between them and each number `K` of moments there is a number of marks for which `4 (K - 1) δ < 1`. -/
theorem enough (K r : ℕ) : ∃ n : ℕ, n ≠ 0 ∧ 4 * (K - 1 : ℝ) * (2 * Real.pi * (r + 1) / n) < 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (4 * (K - 1 : ℝ) * (2 * Real.pi * (r + 1))))
  have n0 : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  refine ⟨n, fun h => by rw [h, Nat.cast_zero] at n0; exact lt_irrefl _ n0, ?_⟩
  rw [← mul_div_assoc, div_lt_one n0]
  exact (le_max_right _ _).trans_lt hn

#print axioms times_apply
#print axioms times_star
#print axioms times_small
#print axioms jump_apply
#print axioms jump_back
#print axioms mark_val
#print axioms turn_near
#print axioms dial_small
#print axioms dial_reading
#print axioms dial_quiet
#print axioms start_place
#print axioms start_one
#print axioms dial_start
#print axioms dial_shows
#print axioms good
#print axioms enough
end Digital
