import Carried

/- The rule that compares the rest at different readings consists of nothing but the questions. Start with a state at one reading and ask neighbouring questions one after the other, in small steps. What is
   left after many steps is the carried state. -/
namespace Stepwise
open Carried Filter
open scoped InnerProductSpace Topology

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {E : ℝ → J →ₗ[ℂ] J} {φ φ' : ℝ → J}

/-- Ask the questions at `d`, `2 d`, `3 d`, … one after the other, `n` of them. -/
noncomputable def ask (E : ℝ → J →ₗ[ℂ] J) (d : ℝ) (x : J) : ℕ → J
  | 0 => x
  | n + 1 => E ((n + 1 : ℕ) * d) (ask E d x n)

/-- A question makes no state longer. -/
theorem short (q : Asks E) (t : ℝ) (x : J) : ‖E t x‖ ≤ ‖x‖ := by
  have h : ‖E t x‖ * ‖E t x‖ ≤ ‖x‖ * ‖E t x‖ := by
    have : ⟪E t x, E t x⟫_ℂ = ⟪x, E t x⟫_ℂ := by rw [q.both, q.twice]
    calc ‖E t x‖ * ‖E t x‖ = ‖⟪E t x, E t x⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast; rw [abs_of_nonneg (by positivity), sq]
      _ = ‖⟪x, E t x⟫_ℂ‖ := by rw [this]
      _ ≤ _ := norm_inner_le_norm _ _
  rcases (norm_nonneg (E t x)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h z

/-- One step makes an error of second order in the length of the step. -/
theorem step (q : Asks E) (a : Along E φ φ') {L : ℝ} (lip : ∀ s t, ‖φ' s - φ' t‖ ≤ L * |s - t|) (s d : ℝ) : ‖E (s + d) (φ s) - φ (s + d)‖ ≤ L * d ^ 2 := by
  have L0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (lip 1 0)
  -- Near `s + d` the curve is a straight line up to second order.
  have g : ∀ x ∈ Set.uIcc (s + d) s, HasDerivWithinAt (fun x => φ x - (x - (s + d)) • φ' (s + d)) (φ' x - φ' (s + d)) (Set.uIcc (s + d) s) x := fun x _ => by
    have := (a.rate x).sub (((hasDerivAt_id x).sub_const (s + d)).smul_const (φ' (s + d)))
    rw [one_smul] at this
    exact this.hasDerivWithinAt
  have b : ∀ x ∈ Set.uIcc (s + d) s, ‖φ' x - φ' (s + d)‖ ≤ L * |d| := fun x hx => by
    refine (lip x (s + d)).trans (mul_le_mul_of_nonneg_left ?_ L0)
    have := Set.abs_sub_left_of_mem_uIcc hx
    rwa [show s - (s + d) = -d by ring, abs_neg] at this
  have := (convex_uIcc (s + d) s).norm_image_sub_le_of_norm_hasDerivWithin_le g b Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [sub_self, zero_smul, sub_zero] at this
  have e : E (s + d) (φ s) - φ (s + d) = E (s + d) (φ s - (s - (s + d)) • φ' (s + d) - φ (s + d)) := by
    have : E (s + d) ((s - (s + d)) • φ' (s + d)) = 0 := by rw [LinearMapClass.map_smul_of_tower, a.none, smul_zero]
    rw [map_sub, map_sub, this, sub_zero, a.on]
  rw [e]
  refine (short q _ _).trans (this.trans (le_of_eq ?_))
  rw [show s - (s + d) = -d by ring, Real.norm_eq_abs, abs_neg, mul_assoc, ← sq, sq_abs]

/-- After `n` steps of the length `d` the error is at most `n` times the error of one step. -/
theorem close (q : Asks E) (a : Along E φ φ') {L : ℝ} (lip : ∀ s t, ‖φ' s - φ' t‖ ≤ L * |s - t|) (d : ℝ) (n : ℕ) : ‖ask E d (φ 0) n - φ (n * d)‖ ≤ n * (L * d ^ 2) := by
  induction n with
  | zero => simp [ask]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * d = n * d + d := by push_cast; ring
    have one := step q a lip (n * d) d
    calc ‖ask E d (φ 0) (n + 1) - φ ((n + 1 : ℕ) * d)‖ = ‖E (n * d + d) (ask E d (φ 0) n - φ (n * d)) + (E (n * d + d) (φ (n * d)) - φ (n * d + d))‖ := by
          rw [ask, e, map_sub]; congr 1; abel
      _ ≤ n * (L * d ^ 2) + L * d ^ 2 := (norm_add_le _ _).trans (add_le_add ((short q _ _).trans ih) one)
      _ = _ := by push_cast; ring

/-- **The comparison is made of questions only.** Ask `n` neighbouring questions between the reading `0` and the reading `t`. For large `n` what is left of a state is the state carried along to `t`. -/
theorem limit (q : Asks E) (a : Along E φ φ') {L : ℝ} (lip : ∀ s t, ‖φ' s - φ' t‖ ≤ L * |s - t|) (t : ℝ) : Tendsto (fun n : ℕ => ask E (t / n) (φ 0) n) atTop (𝓝 (φ t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun n : ℕ => L * t ^ 2 / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have := close q a lip (t / n) n
  rw [mul_div_cancel₀ _ n0] at this
  refine this.trans (le_of_eq ?_)
  field_simp

#print axioms short
#print axioms step
#print axioms close
#print axioms limit
end Stepwise
