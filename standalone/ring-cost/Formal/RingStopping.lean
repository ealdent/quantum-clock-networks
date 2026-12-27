import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Ring Cost, pp. 4–5. Finite branching and arbitrary finite depth.
A single conditional expectation selects a path to the first darkening step.
The model assumes the prefix martingale equations and quantitative terminal
bounds. Obtaining these from instruments and weak limits is a separate step.
-/
noncomputable section
namespace RingStopping

/-- Ignore children of zero trace. Count remaining time from a common horizon.
A leaf may stop early. No bound shared by different trees is required. -/
structure Tree (V : Type*) where
  children : V → Finset V
  time : V → ℕ
  step : ∀ v w, w ∈ children v → time v = time w + 1
  prob : V → V → ℝ
  positive : ∀ v w, w ∈ children v → 0 < prob v w
  total : ∀ v, (children v).Nonempty → ∑ w ∈ children v, prob v w = 1

variable {V : Type*} (T : Tree V)
namespace Tree

def Fair (f : V → ℝ) : Prop :=
  ∀ v, (T.children v).Nonempty → ∑ w ∈ T.children v, T.prob v w * f w = f v

def backward (g : V → ℝ) : ℕ → V → ℝ
  | 0, v => g v
  | n + 1, v => if (T.children v).Nonempty then
      ∑ w ∈ T.children v, T.prob v w * backward g n w else g v

def expect (g : V → ℝ) (v : V) : ℝ := T.backward g (T.time v) v

theorem at_leaf (g : V → ℝ) (v : V) (h : ¬(T.children v).Nonempty) :
    T.expect g v = g v := by
  unfold expect
  cases T.time v <;> simp [backward, h]

theorem fair_expect (g : V → ℝ) : T.Fair (T.expect g) := by
  intro v h
  obtain ⟨w, hw⟩ := id h
  change _ = T.backward g (T.time v) v
  rw [T.step v w hw, backward, if_pos h]
  apply Finset.sum_congr rfl
  intro u hu
  have eq := Nat.succ.inj ((T.step v u hu).symm.trans (T.step v w hw))
  rw [expect, eq]

theorem fair_const (c : ℝ) : T.Fair (fun _ => c) := by
  intro v hv
  rw [← Finset.sum_mul, T.total v hv, one_mul]

variable {T} {f g : V → ℝ}

theorem Fair.sub (hf : T.Fair f) (hg : T.Fair g) : T.Fair (fun v => f v - g v) := by
  intro v hv
  simp only [mul_sub, Finset.sum_sub_distrib, hf v hv, hg v hv]

theorem Fair.scale (hf : T.Fair f) (c : ℝ) : T.Fair (fun v => c * f v) := by
  intro v hv
  simp only [mul_left_comm (T.prob v _) c, ← Finset.mul_sum, hf v hv]

/-- A comparison on leaves propagates to all prefixes. -/
theorem Fair.compare (hf : T.Fair f) (hg : T.Fair g)
    (leaves : ∀ v, ¬(T.children v).Nonempty → f v ≤ g v) (v : V) : f v ≤ g v := by
  suffices ∀ n, T.time v < n → f v ≤ g v from this _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    intro hn
    by_cases h : (T.children v).Nonempty
    · rw [← hf v h, ← hg v h]
      refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (ih w ?_)
        (T.positive v w hw).le
      rw [T.step v w hw] at hn
      exact Nat.lt_of_succ_lt_succ hn
    · exact leaves v h

theorem Fair.continue_above (hf : T.Fair f) {v : V} (hv : (T.children v).Nonempty)
    {t : ℝ} (high : t < f v) : ∃ w ∈ T.children v, t < f w := by
  by_contra! none
  have le := Finset.sum_le_sum (s := T.children v)
    (fun w hw => mul_le_mul_of_nonneg_left (none w hw) (T.positive v w hw).le)
  rw [hf v hv, ← Finset.sum_mul, T.total v hv, one_mul] at le
  exact high.not_ge le

end Tree

/-- All vertices through the end of this path satisfy P. -/
inductive Prefix (P : V → Prop) (root : V) : V → Prop where
  | start : P root → Prefix P root root
  | extend {v w} : Prefix P root v → w ∈ T.children v → P w → Prefix P root w

variable {T} {v root : V} {P : V → Prop}

theorem Prefix.last (path : Prefix T P root v) : P v := by
  cases path <;> assumption

/-- Follow an above-threshold average until the first failure of P. -/
theorem crossing {f : V → ℝ} (hf : T.Fair f) {t : ℝ} (high : t < f root) (first : P root)
    (last : ∀ v, ¬(T.children v).Nonempty → t < f v → ¬P v) :
    ∃ v w, Prefix T (fun u => t < f u ∧ P u) root v ∧
      w ∈ T.children v ∧ t < f w ∧ ¬P w := by
  classical
  suffices ∀ n u, T.time u < n → Prefix T (fun x => t < f x ∧ P x) root u →
      ∃ v w, Prefix T (fun x => t < f x ∧ P x) root v ∧
        w ∈ T.children v ∧ t < f w ∧ ¬P w from
    this _ root (Nat.lt_succ_self _) (.start ⟨high, first⟩)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro u hn path
    obtain ⟨hu, pu⟩ := path.last
    have more : (T.children u).Nonempty := by
      by_contra leaf
      exact last u leaf hu pu
    obtain ⟨w, hw, highw⟩ := hf.continue_above more hu
    by_cases keep : P w
    · rw [T.step u w hw] at hn
      exact ih w (Nat.lt_of_succ_lt_succ hn) (.extend path hw ⟨highw, keep⟩)
    · exact ⟨u, w, path, hw, highw, keep⟩

theorem Prefix.imp {R : V → Prop} (path : Prefix T P root v) (h : ∀ u, P u → R u) :
    Prefix T R root v := by
  induction path with
  | start a => exact .start (h _ a)
  | extend _ hw a ih => exact .extend ih hw (h _ a)

/-- The two corners, the reference nonconstant and the other tested inputs.
In the note the last family includes the satellite swaps. -/
structure Weights (T : Tree V) (I : Type*) where
  a : V → ℝ
  b : V → ℝ
  q : V → ℝ
  p : I → V → ℝ
  posA : ∀ v, 0 ≤ a v
  posB : ∀ v, 0 ≤ b v
  posQ : ∀ v, 0 ≤ q v
  posP : ∀ i v, 0 ≤ p i v
  fairA : T.Fair a
  fairB : T.Fair b
  fairQ : T.Fair q
  fairP : ∀ i, T.Fair (p i)

namespace Weights
variable {I : Type*} [Fintype I] (W : Weights T I)

def loss (v : V) : ℝ := ∑ i, |W.p i v - W.q v|

def event (c η r : ℝ) (v : V) : ℝ :=
  if c ≤ W.a v ∧ c ≤ W.b v ∧ W.q v < r * η then 1 else 0

def safe (η ε : ℝ) (v : V) : Prop :=
  η ≤ W.a v ∧ η ≤ W.b v ∧ ∀ i, |W.p i v - W.q v| ≤ ε

def above (r : ℝ) (v : V) : Prop := r * min (W.a v) (W.b v) ≤ W.q v

theorem loss_nonneg (v : V) : 0 ≤ T.expect W.loss v :=
  (T.fair_const 0).compare (T.fair_expect W.loss) (fun u leaf => by
    rw [T.at_leaf _ u leaf]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _) v

theorem loss_bound (i : I) (v : V) :
    |W.p i v - W.q v| ≤ T.expect W.loss v := by
  have atEnd (u : V) (leaf : ¬(T.children u).Nonempty) :
      |W.p i u - W.q u| ≤ T.expect W.loss u := by
    rw [T.at_leaf _ u leaf]
    exact Finset.single_le_sum (f := fun j => |W.p j u - W.q u|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact ((W.fairP i).sub W.fairQ).compare (T.fair_expect W.loss)
      (fun u leaf => (le_abs_self _).trans (atEnd u leaf)) v
  · exact (W.fairQ.sub (W.fairP i)).compare (T.fair_expect W.loss) (fun u leaf => by
      rw [← neg_sub]
      exact (neg_le_abs _).trans (atEnd u leaf)) v

omit [Fintype I] in
theorem event_bounds (c η r : ℝ) (v : V) :
    let m := T.expect (W.event c η r) v
    m ≤ 1 ∧ c * m ≤ W.a v ∧ c * m ≤ W.b v := by
  let E := W.event c η r
  have h := T.fair_expect E
  refine ⟨h.compare (T.fair_const 1) ?_ v, (h.scale c).compare W.fairA ?_ v,
    (h.scale c).compare W.fairB ?_ v⟩
  all_goals
    intro u leaf
    rw [T.at_leaf _ u leaf]
    unfold E event
    split
  · exact le_rfl
  · exact zero_le_one
  · rename_i hit
    simpa only [mul_one] using hit.1
  · simpa only [mul_zero] using W.posA u
  · rename_i hit
    simpa only [mul_one] using hit.2.1
  · simpa only [mul_zero] using W.posB u

variable {c δ ε r : ℝ}

/-- A lower bound on one average controls both corners and every deviation. -/
theorem safe_of_high (hc : 0 < c) (hd : 0 < δ) (he : 0 < ε) (v : V)
    (high : ε * δ < ε * T.expect (W.event c (c*δ) r) v - T.expect W.loss v) :
    W.safe (c*δ) ε v := by
  obtain ⟨one, a, b⟩ := W.event_bounds c (c*δ) r v
  have zero := W.loss_nonneg v
  have floor : δ < T.expect (W.event c (c*δ) r) v := by
    apply lt_of_mul_lt_mul_left _ he.le
    linarith only [high, zero]
  have small : T.expect W.loss v ≤ ε := by
    linarith only [high, mul_pos he hd, mul_le_mul_of_nonneg_left one he.le]
  exact ⟨(mul_le_mul_of_nonneg_left floor.le hc.le).trans a,
    (mul_le_mul_of_nonneg_left floor.le hc.le).trans b,
    fun i => (W.loss_bound i v).trans small⟩

/-- If the chance of bright corners with a small terminal reference weight
exceeds δ plus the expected loss divided by ε, a crossing exists. The entire
prefix through its parent stays above threshold, and both endpoints are safe. -/
theorem select (hc : 0 < c) (hd : 0 < δ) (he : 0 < ε) (hr : 0 < r)
    (first : W.above r root)
    (budget : ε * δ < ε * T.expect (W.event c (c*δ) r) root - T.expect W.loss root) :
    ∃ v w, Prefix T (fun u => W.safe (c*δ) ε u ∧ W.above r u) root v ∧
      w ∈ T.children v ∧ W.safe (c*δ) ε w ∧ W.q w < r * min (W.a w) (W.b w) := by
  let E := W.event c (c*δ) r
  let f := fun v => ε * T.expect E v - T.expect W.loss v
  have hf : T.Fair f := ((T.fair_expect E).scale ε).sub (T.fair_expect W.loss)
  have good (v : V) (high : ε * δ < f v) := W.safe_of_high hc hd he (r := r) v high
  have last (v : V) (leaf : ¬(T.children v).Nonempty) (high : ε * δ < f v) :
      ¬ W.above r v := by
    obtain ⟨a, b, _⟩ := good v high
    unfold f at high
    rw [T.at_leaf E v leaf] at high
    unfold E event at high
    split at high
    · rename_i hit
      exact not_le.mpr (hit.2.2.trans_le (mul_le_mul_of_nonneg_left (le_min a b) hr.le))
    · linarith only [high, W.loss_nonneg v, mul_pos he hd]
  obtain ⟨v, w, path, edge, high, low⟩ := crossing hf budget first last
  exact ⟨v, w, path.imp (fun u h => ⟨good u h.1, h.2⟩), edge, good w high, lt_of_not_ge low⟩

omit [Fintype I] in
/-- At the parent every tested weight is close to q even in relative error. -/
theorem relative {η : ℝ} (hη : 0 < η) (hr : 0 < r)
    (ok : W.safe η ε v) (up : W.above r v) (i : I) :
    r * η ≤ W.q v ∧ |W.p i v / W.q v - 1| ≤ ε / (r * η) := by
  have floor := (mul_le_mul_of_nonneg_left (le_min ok.1 ok.2.1) hr.le).trans up
  have pos := (mul_pos hr hη).trans_le floor
  refine ⟨floor, ?_⟩
  rw [div_sub_one pos.ne', abs_div, abs_of_pos pos]
  exact div_le_div₀ ((abs_nonneg _).trans (ok.2.2 i)) (ok.2.2 i) (mul_pos hr hη) floor

/-- Specialize to the terminal probability and error budgets of the note.
One can take ε = r³. Then the parent's relative error is at most r²/η,
while the child's reference and all tested weights tend to zero with r. -/
theorem finite_stopping {d : ℝ} (hc : 0 < c)
    (he : 0 < ε) (small : ε < d/4) (hr : 0 < r) (unit : r ≤ 1)
    (start : W.a root = W.q root) (bounded : ∀ u, W.a u ≤ 1)
    (chance : d/2 ≤ T.expect (W.event c (c*(d/4)) r) root)
    (lossBudget : T.expect W.loss root ≤ ε^2) :
    let η := c * (d/4)
    ∃ v w, Prefix T (fun u => W.safe η ε u ∧ W.above r u) root v ∧ w ∈ T.children v ∧
      r * η ≤ W.q v ∧ (∀ i, |W.p i v / W.q v - 1| ≤ ε / (r * η)) ∧
      W.safe η ε w ∧ W.q w < r * min (W.a w) (W.b w) ∧
      |W.q w| < r ∧ ∀ i, |W.p i w| < r + ε := by
  have quarter := he.trans small
  have first : W.above r root := by
    calc
      r * min (W.a root) (W.b root) ≤ r * W.a root :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le
      _ ≤ W.a root := mul_le_of_le_one_left (W.posA root) unit
      _ = W.q root := start
  have budget : ε * (d/4) < ε * T.expect (W.event c (c*(d/4)) r) root -
      T.expect W.loss root := by
    linarith only [mul_lt_mul_of_pos_left small he, mul_le_mul_of_nonneg_left chance he.le,
      lossBudget]
  obtain ⟨v, w, path, edge, ok, down⟩ := W.select hc quarter he hr first budget
  obtain ⟨parent, up⟩ := path.last
  have floor := (mul_le_mul_of_nonneg_left (le_min parent.1 parent.2.1) hr.le).trans up
  have low := down.trans_le (mul_le_of_le_one_right hr.le ((min_le_left _ _).trans (bounded w)))
  refine ⟨v, w, path, edge, floor, fun i =>
    (W.relative (mul_pos hc quarter) hr parent up i).2, ok, down, ?_, fun i => ?_⟩
  · rwa [abs_of_nonneg (W.posQ w)]
  rw [abs_of_nonneg (W.posP i w)]
  linarith only [low, (abs_le.mp (ok.2.2 i)).2]

end Weights

/-! A two-outcome check with nonzero terminal error. These are abstract
probabilities on a tree, without any claim of a physical receiver. -/
namespace Example

def split : Tree (Option Bool) where
  children v := if v = none then {some false, some true} else ∅
  time v := if v = none then 1 else 0
  step := by intro v w h; cases v <;> cases w <;> simp_all
  prob _ _ := 1/2
  positive := by intros; norm_num
  total := by intro v h; cases v <;> simp at *

def weights : Weights split Unit where
  a _ := 1/2
  b _ := 1/2
  q v := match v with | none => 1/2 | some false => 0 | some true => 1
  p _ v := match v with | none => 1/2 | some false => 1/4096 | some true => 4095/4096
  posA := by intro v; norm_num
  posB := by intro v; norm_num
  posQ := by intro v; split <;> norm_num
  posP := by intro i v; split <;> norm_num
  fairA := split.fair_const _
  fairB := split.fair_const _
  fairQ := by intro v h; cases v <;> simp [split] at *
  fairP := by intro i v h; cases v <;> simp [split] at *; norm_num

/-- The first child has zero reference weight and a small positive deviation.
Both children contribute to the expected loss, exactly ε² with ε = 1/64. -/
theorem binary_example :
    ∃ v w, Prefix split (fun u => weights.safe (1/8) (1/64) u ∧ weights.above (1/4) u)
      none v ∧ w ∈ split.children v ∧ |weights.p () w| < 1/4 + 1/64 := by
  have chance : (1:ℝ)/2 ≤ split.expect (weights.event (1/2) (1/2*(1/4)) (1/4)) none := by
    norm_num [Tree.expect, Tree.backward, split, weights, Weights.event]
  have loss : split.expect weights.loss none ≤ (1/64:ℝ)^2 := by
    norm_num [Tree.expect, Tree.backward, split, weights, Weights.loss, abs_of_neg]
  obtain ⟨v, w, path, edge, _, _, _, _, _, close⟩ :=
    weights.finite_stopping (c := 1/2) (d := 1) (ε := 1/64) (r := 1/4) (root := none)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl (by intro u; norm_num [weights]) chance loss
  refine ⟨v, w, ?_, edge, close ()⟩
  norm_num at path ⊢
  exact path

end Example
end RingStopping
