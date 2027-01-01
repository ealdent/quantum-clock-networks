import Meek
import Window
import Metric
import Mathlib.Analysis.InnerProductSpace.Dual

/- **The metric is an observable.** At one sharp instant the metric has mean values but it is not an operator. Averaged over a bell curve in time, however narrow, it is one: symmetric, positive, and defined on a dense set of states. -/
namespace Observe
open Swaps Mirror Weave Entries Relations Conjugate Shift Symmetric Glide Evolve Faithful Metric Meek Window
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-- The bell curve for complex instants. -/
noncomputable def bellC (b c : ℝ) (ζ : ℂ) : ℂ := Complex.exp (-(b * (ζ - c) ^ 2))

theorem bellC_real (b c x : ℝ) : bellC b c x = bell b c x := by
  rw [bellC, bell, Complex.ofReal_exp]
  push_cast
  rfl

theorem bellC_low {b : ℝ} (hb : 0 < b) (c x : ℝ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ‖bellC b c (x + y * Complex.I)‖ ≤ Real.exp b * bell b c x := by
  rw [bellC, Complex.norm_exp, bell, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have : (-((b : ℂ) * ((x : ℂ) + y * Complex.I - c) ^ 2)).re = b * y ^ 2 + -(b * (x - c) ^ 2) := by
    simp [sq]
    ring
  rw [this]
  have : y ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem bellC_smooth (b c : ℝ) : Differentiable ℂ (bellC b c) := by unfold bellC; fun_prop

/-- The strip between the real instants and those moved up by one. -/
def strip : Set ℂ := {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ 1}

/-- What two states have in common after one letter has been taken from each, for complex instants. -/
noncomputable def shared (a b c : Bool) (k m : Ahead) (s t : Acts) (ζ : ℂ) : ℂ :=
  meet (wipe a c (-(ζ * Complex.I) + k.bar.1) (bar facing s)) (shift ⟨m.1 + k.bar.1, by rw [Complex.add_re]; linarith [m.2, k.bar.2]⟩ (wipe b c (ζ * Complex.I + m.1) t))

theorem shared_calm (a b c : Bool) {k m : Ahead} (hk : 1 / 2 < k.1.re) (hm : 3 / 2 < m.1.re) (s t : Acts) : Calm strip (shared a b c k m s t) := by
  have hk' : k.bar.1.re = k.1.re := Complex.conj_re _
  have l := (Tied.const (V := strip) (bar facing s)).wipe (y := fun ζ => -(ζ * Complex.I) + k.bar.1) (by fun_prop) (fun ζ h => by
    have := h.1
    simp [hk']
    linarith) a c
  have r := (Tied.const (V := strip) t).wipe (y := fun ζ => ζ * Complex.I + m.1) (by fun_prop) (fun ζ h => by
    have := h.2
    simp
    linarith) b c
  exact l.pair (r.map (shift ⟨m.1 + k.bar.1, by rw [Complex.add_re]; linarith [m.2, k.bar.2]⟩)) meet

/-- At a real instant this is a part of the metric. -/
theorem shared_real (a b c : Bool) {k m : Ahead} (hk : 1 / 2 < k.1.re) (hm : 1 / 2 < m.1.re) (s t : Acts) {u v : Deep (1 / 2)} (hv : slide k (state s : State) = v.1) (hu : slide m (state t : State) = u.1) (w : ℝ) : shared a b c k m s t w = ⟪feel a c w v, feel b c w u⟫_ℂ := by
  rw [feel_eq a c w v hk hv, feel_eq b c w u hm hu]
  have h : product (back (move k (lower a c (spot w k hk) (state s)))) (move m (lower b c (spot w m hm) (state t))) = product (lower a c (spot w k hk).bar (back (state s))) (move ⟨m.1 + k.bar.1, by rw [Complex.add_re]; linarith [m.2, k.bar.2]⟩ (lower b c (spot w m hm) (state t))) := by
    rw [back_move, back_lower, product_move, move_add]
  refine Eq.trans ?_ h.symm
  rw [back_state, lower_state, lower_state, move_state, product_state, shared]
  have : (spot w k hk).bar.1 = -((w : ℂ) * Complex.I) + k.bar.1 := by
    show conj ((w : ℂ) * Complex.I + k.1) = _
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rfl
  rw [this]
  rfl

/-- The point one Planck time to the right, at the instant `w`. -/
def beside (w : ℝ) : Right := ⟨1 - w * Complex.I, by simp; norm_num⟩

theorem back_steep (m : Ahead) (hm : 3 / 2 < m.1.re) (w : ℝ) : 1 / 2 < (w * Complex.I - 1 + m.1).re := by
  simp
  linarith

/-- The state that the metric makes, one step up. -/
noncomputable def made (a b c : Bool) (m : Ahead) (hm : 3 / 2 < m.1.re) (t : Acts) (w : ℝ) : State := entry a c (beside w) (move m (lower b c ⟨w * Complex.I - 1 + m.1, back_steep m hm w⟩ (state t)))

/-- The same state, with its length. -/
noncomputable def built (a b c : Bool) (m : Ahead) (hm : 3 / 2 < m.1.re) (t : Acts) (w : ℝ) : Waves := made a b c m hm t w

theorem built_inner (a b c : Bool) (m : Ahead) (hm : 3 / 2 < m.1.re) (t : Acts) (w : ℝ) : ⟪built a b c m hm t w, built a b c m hm t w⟫_ℂ = product (back (made a b c m hm t w)) (made a b c m hm t w) := rfl

/-- **One step up it is the overlap with an honest state.** -/
theorem shared_up (a b c : Bool) (k m : Ahead) (hm : 3 / 2 < m.1.re) (s t : Acts) (w : ℝ) : shared a b c k m s t (w + Complex.I) = product (back (move k (state s))) (made a b c m hm t w) := by
  have e1 : -(((w : ℂ) + Complex.I) * Complex.I) + k.bar.1 = (shifted k.bar (beside w)).1 := by
    show _ = 1 - (w : ℂ) * Complex.I + k.bar.1
    rw [add_mul, Complex.I_mul_I]
    ring
  have e2 : ((w : ℂ) + Complex.I) * Complex.I + m.1 = w * Complex.I - 1 + m.1 := by
    rw [add_mul, Complex.I_mul_I]
    ring
  have e : shared a b c k m s t (w + Complex.I) = product (lower a c (shifted k.bar (beside w)) (back (state s))) (move ⟨m.1 + k.bar.1, by rw [Complex.add_re]; linarith [m.2, k.bar.2]⟩ (lower b c ⟨w * Complex.I - 1 + m.1, back_steep m hm w⟩ (state t))) := by
    rw [back_state, lower_state, lower_state, move_state, product_state, shared, e1, e2]
  rw [e, back_move, made, product_comm (move k.bar _), product_entry, product_comm, ← move_add, lower_move, product_move]

/-- **These states have bounded lengths.** -/
theorem made_bounded (a b c : Bool) (m : Ahead) (hm : 3 / 2 < m.1.re) (t : Acts) : ∃ C, 0 ≤ C ∧ ∀ w, ‖built a b c m hm t w‖ ≤ C := by
  let V : Set ℂ := {ζ | ζ.im = 0}
  have hm' : m.bar.1.re = m.1.re := Complex.conj_re _
  -- the state without its last letter, and its reflection
  have r : Tied V fun ζ => shift m (wipe b c (ζ * Complex.I - 1 + m.1) t) := ((Tied.const t).wipe (y := fun ζ => ζ * Complex.I - 1 + m.1) (by fun_prop) (fun ζ h => by
    have : ζ.im = 0 := h
    simp [this]
    linarith) b c).map _
  have l : Tied V fun ζ => shift m.bar (wipe b c (-(ζ * Complex.I) - 1 + m.bar.1) (bar facing t)) := ((Tied.const (bar facing t)).wipe (y := fun ζ => -(ζ * Complex.I) - 1 + m.bar.1) (by fun_prop) (fun ζ h => by
    have : ζ.im = 0 := h
    simp [this, hm']
    linarith) b c).map _
  have one : ∀ (e f g h : Bool), Calm V fun ζ => meet (wipe e f (1 - ζ * Complex.I) (shift m.bar (wipe b c (-(ζ * Complex.I) - 1 + m.bar.1) (bar facing t)))) (wipe g h (1 + ζ * Complex.I) (shift m (wipe b c (ζ * Complex.I - 1 + m.1) t))) := fun e f g h =>
    (l.wipe (y := fun ζ => 1 - ζ * Complex.I) (by fun_prop) (fun ζ h => by
      have : ζ.im = 0 := h
      simp [this]
      norm_num) e f).pair (r.wipe (y := fun ζ => 1 + ζ * Complex.I) (by fun_prop) (fun ζ h => by
      have : ζ.im = 0 := h
      simp [this]
      norm_num) g h) meet
  choose D hD using fun e f g h => (one e f g h).2
  -- the length in terms of these overlaps
  have len : ∀ w : ℝ, ⟪built a b c m hm t w, built a b c m hm t w⟫_ℂ = (3 : ℂ)⁻¹ * (2 * meet (wipe a c (1 - w * Complex.I) (shift m.bar (wipe b c (-(w * Complex.I) - 1 + m.bar.1) (bar facing t)))) (wipe a c (1 + w * Complex.I) (shift m (wipe b c (w * Complex.I - 1 + m.1) t)))
      + 2 * meet (wipe a c (1 - w * Complex.I) (shift m.bar (wipe b c (-(w * Complex.I) - 1 + m.bar.1) (bar facing t)))) (wipe a c (1 + w * Complex.I) (shift m (wipe b c (w * Complex.I - 1 + m.1) t)))
      + ∑ n, (meet (wipe a n (1 - w * Complex.I) (shift m.bar (wipe b c (-(w * Complex.I) - 1 + m.bar.1) (bar facing t)))) (wipe a n (1 + w * Complex.I) (shift m (wipe b c (w * Complex.I - 1 + m.1) t)))
        + meet (wipe a n (1 - w * Complex.I) (shift m.bar (wipe b c (-(w * Complex.I) - 1 + m.bar.1) (bar facing t)))) (wipe a n (1 + w * Complex.I) (shift m (wipe b c (w * Complex.I - 1 + m.1) t))))) := fun w => by
    let y : Right := ⟨w * Complex.I - 1 + m.1, back_steep m hm w⟩
    have hy : y.bar.1 = -((w : ℂ) * Complex.I) - 1 + m.bar.1 := by
      show conj ((w : ℂ) * Complex.I - 1 + m.1) = _
      rw [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_one, mul_neg]
      rfl
    have hz : (beside w).bar.1 = 1 + (w : ℂ) * Complex.I := by
      show conj (1 - (w : ℂ) * Complex.I) = _
      rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_one, mul_neg, sub_neg_eq_add]
    have sum : (beside w).bar.1 + (beside w).1 = 2 := by
      rw [hz]
      show 1 + (w : ℂ) * Complex.I + (1 - (w : ℂ) * Complex.I) = 2
      ring
    have h : product (back (entry a c (beside w) (move m (lower b c y (state t))))) (entry a c (beside w) (move m (lower b c y (state t)))) = product (move m.bar (lower b c y.bar (back (state t)))) (lower a c (beside w).bar (entry a c (beside w) (move m (lower b c y (state t))))) := by
      rw [back_entry, product_entry, back_move, back_lower]
    rw [built_inner]
    refine Eq.trans h ?_
    have m' : ∀ (p : State) (e f : Bool) (x : State), product p (entry e f (beside w) x) = product (lower e f (beside w) p) x := fun p e f x => by rw [product_comm, product_entry, product_comm]
    rw [exchange, sum]
    simp only [if_true, map_smul, map_add, map_sum, m', smul_eq_mul, back_state, lower_state, move_state, product_state, hy, hz]
    rw [show (2 : ℂ) ^ 2 - 1 = 3 by norm_num, show (2 : ℂ) - 1 = 1 by norm_num]
    simp only [mul_one, one_mul]
    rfl
  let E := 3⁻¹ * (2 * |D a c a c| + 2 * |D a c a c| + ∑ n, (|D a n a n| + |D a n a n|))
  have E0 : 0 ≤ E := by positivity
  refine ⟨Real.sqrt E, Real.sqrt_nonneg _, fun w => Real.le_sqrt_of_sq_le ?_⟩
  have hw : (w : ℂ) ∈ V := Complex.ofReal_im w
  have bound : ∀ e f g h, _ ≤ |D e f g h| := fun e f g h => (hD e f g h w hw).trans (le_abs_self _)
  have n : ‖built a b c m hm t w‖ ^ 2 = ‖⟪built a b c m hm t w, built a b c m hm t w⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  rw [n, len, norm_mul, norm_inv]
  have three : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [three]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (norm_add_le _ _).trans (add_le_add (bound a n a n) (bound a n a n)))))
  · rw [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (bound a c a c) (by norm_num)
  · rw [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (bound a c a c) (by norm_num)

#print axioms bellC_real
#print axioms bellC_low
#print axioms bellC_smooth
#print axioms shared_calm
#print axioms shared_real
#print axioms back_steep
#print axioms built_inner
#print axioms shared_up
#print axioms made_bounded
end Observe
