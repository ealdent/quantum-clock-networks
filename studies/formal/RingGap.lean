import Formal.RingCrossing
import Formal.RingStopping

/-!
The continuation principle uses only linearity and the fact that a
conditional mean strictly above a number has a successor above it.
This also admits nondiscrete outcomes. An instance for the original
finite probability trees is given at the end.
-/
noncomputable section
namespace RingGap
open RingRows RingTensor RingLimit RingCrossing RingStopping

universe u
structure History (V : Type u) where
  next : V → V → Prop
  height : V → ℕ
  shorter : ∀ v w, next v w → height w < height v
  Fair : (V → ℝ) → Prop
  constant : ∀ c : ℝ, Fair (fun _ => c)
  sub : ∀ {f g}, Fair f → Fair g → Fair (fun v => f v - g v)
  mul : ∀ c : ℝ, ∀ {f}, Fair f → Fair (fun v => c * f v)
  select : ∀ {f}, Fair f → ∀ {v}, (∃ w, next v w) → ∀ {a}, a < f v →
    ∃ w, next v w ∧ a < f w

variable {V : Type u} {m : Mode} {r : ℝ}

namespace History
variable (T : History V) {f g : V → ℝ}

def terminal (v : V) := ¬ ∃ w, T.next v w

theorem add (hf : T.Fair f) (hg : T.Fair g) : T.Fair (fun v => f v + g v) := by
  simpa only [zero_sub, sub_neg_eq_add] using T.sub hf (T.sub (T.constant 0) hg)

theorem sum {I : Type*} (s : Finset I) (F : V → I → ℝ)
    (h : ∀ i, T.Fair (fun v => F v i)) : T.Fair (fun v => ∑ i ∈ s, F v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using T.constant 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact T.add (h a) ih

/-- The only induction on the horizon. A terminal can occur early. -/
theorem trace (hf : T.Fair f) {a : ℝ} {P : V → Prop} (v : V)
    (start : a < f v) (initial : P v)
    (keep : ∀ i j, T.next i j → a < f i → a < f j → P i → P j) :
    ∃ w, T.terminal w ∧ a < f w ∧ P w := by
  suffices ∀ n, T.height v < n → ∃ w, T.terminal w ∧ a < f w ∧ P w from
    this _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    intro hn
    by_cases h : ∃ w, T.next v w
    · obtain ⟨w, hw, high⟩ := T.select hf h start
      exact ih w high (keep _ _ hw start high initial)
        (lt_of_lt_of_le (T.shorter v w hw) (Nat.lt_succ_iff.mp hn))
    · exact ⟨v,h,start,initial⟩

theorem compare (hf : T.Fair f) (hg : T.Fair g)
    (leaves : ∀ v, T.terminal v → f v ≤ g v) (v : V) : f v ≤ g v := by
  by_contra! h
  obtain ⟨w,hw,bad,_⟩ := T.trace (T.sub hf hg) (P := fun _ => True)
    v (sub_pos.mpr h) trivial (by intros; trivial)
  exact (sub_pos.mp bad).not_ge (leaves w hw)
end History

/-- The score loss may dominate the selected-grid error, for example by
summing the squared errors over the entire calibrated forest. -/
structure Model (T : History V) (m : Mode) (E : V → Tests) (loss : V → ℝ) : Prop where
  weight : ∀ z w, T.Fair (fun i => E i z w)
  cost : T.Fair loss
  step : ∀ i j, T.next i j → LocalStep m (E i) (E j)
  row : ∀ i, T.terminal i → ∃ v ∈ allowed m, E i = leaf m v ∧ defect m v ≤ loss i

variable {T : History V} {E : V → Tests} {loss : V → ℝ}

namespace Model
variable (h : Model T m E loss)
include h

theorem fair_q : T.Fair (fun i => q m (E i)) := h.weight _ _

theorem fair_gain : T.Fair (fun i => gain m (E i)) := by
  simp only [gain, div_eq_inv_mul]
  exact T.sub (T.mul _ (T.add (h.weight _ _) (h.weight _ _))) (T.mul _ h.fair_q)

theorem fair_excess : T.Fair (fun i => excess m (E i)) := by
  apply T.sum middle (fun i => charge m (E i))
  intro z
  exact T.sub (T.add (h.weight _ _) (h.weight _ _)) (T.mul 2 h.fair_q)

theorem loss_nonneg (i : V) : 0 ≤ loss i := by
  refine T.compare (T.constant 0) h.cost ?_ i
  intro j hj
  obtain ⟨v,_,_,bound⟩ := h.row _ hj
  exact (defect_nonneg m v).trans bound

theorem safe {η τ lam : ℝ} (ep : 0 < η) (tp : 0 < τ)
    {f : V → ℝ} (hf : T.Fair f)
    (bound : ∀ i, T.terminal i → f i ≤ envelope m lam τ (E i))
    {v : V} (hv : η < f v) : Safe m η τ (E v) := by
  have corner (i : V) (hi : T.terminal i) :=
    le_min_iff.mp (le_min_iff.mp (bound i hi)).1
  refine ⟨hv.le.trans (T.compare hf (h.weight left left) (fun i hi => (corner i hi).1) v),
    hv.le.trans (T.compare hf (h.weight right right) (fun i hi => (corner i hi).2) v), ?_⟩
  intro z hz
  have top (i : V) (hi : T.terminal i) :
      |E i z (ref m) - q m (E i)| ≤ τ - τ*f i := by
    have upper := (le_min_iff.mp (le_min_iff.mp (bound i hi)).2).1
    have l : scatter m (E i) / τ ≤ 1 - f i := by linarith
    have d : |E i z (ref m) - q m (E i)| ≤ scatter m (E i) :=
      Finset.single_le_sum (f := fun a => |E i a (ref m) - q m (E i)|)
        (fun _ _ => abs_nonneg _) hz
    exact d.trans (((div_le_iff₀ tp).mp l).trans_eq (by ring))
  have hr := T.sub (T.constant τ) (T.mul τ hf)
  have le : τ - τ*f v ≤ τ := sub_le_self _ (mul_nonneg tp.le (ep.trans hv).le)
  apply abs_sub_le_iff.mpr
  constructor
  · exact (T.compare (T.sub (h.weight z (ref m)) h.fair_q) hr
      (fun i hi => (le_abs_self _).trans (top i hi)) v).trans le
  · exact (T.compare (T.sub h.fair_q (h.weight z (ref m))) hr (fun i hi => by
      rw [← neg_sub]
      exact (neg_le_abs _).trans (top i hi)) v).trans le

/-- A fair witness dominated on terminals by the four constraints cannot
start high. A crossing would create a forbidden Bell contraction. -/
theorem barrier (c : Cut r) {f : V → ℝ} (hf : T.Fair f)
    (bound : ∀ i, T.terminal i → f i ≤ envelope m c.level c.width (E i))
    (v : V) (start : c.level ≤ q m (E v)) : f v ≤ c.η := by
  by_contra! high
  have good := fun i (hi : c.η < f i) => h.safe c.positive c.width_pos hf bound hi
  obtain ⟨w,hw,above,bright⟩ := T.trace hf (P := fun i => c.level ≤ q m (E i))
    v high start (fun i j edge u v => c.no_jump (h.step i j edge) (good i u) (good j v))
  have low := (le_min_iff.mp (le_min_iff.mp (bound w hw)).2).2
  have zero := sub_nonpos.mpr ((one_le_div c.level_pos).mpr bright)
  rw [max_eq_left zero] at low
  exact (c.positive.trans above).not_ge low

end Model

theorem at_root (m : Mode) {F : Tests} (uniform : ∀ z w, F z w = r) :
    q m F = r ∧ gain m F = r/4 ∧ excess m F = 0 := by
  refine ⟨uniform _ _, ?_, ?_⟩
  · simp only [gain, q, uniform]
    ring
  · apply Finset.sum_eq_zero
    intro z _
    simp only [charge, q, uniform]
    ring

/-- A strictly positive lower bound, chosen before the history, its
depth, branching, adaptive choices, or even its underlying vertex type. -/
theorem uniform_gap (m : Mode) (r : ℝ) (hr : 0 < r) (cap : r ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type u} {T : History V} {E : V → Tests} {loss : V → ℝ},
      Model T m E loss → ∀ root : V, (∀ z w, E root z w = r) → δ ≤ loss root := by
  let c := choose r hr cap
  obtain ⟨K,C,_,hc,le⟩ := uniform_leaf m c.level c.width c.positive
  have pos : 0 < C+1 := by linarith
  refine ⟨c.η/(C+1), div_pos c.positive pos, ?_⟩
  intro V T E loss h v uniform
  let f (i : V) := gain m (E i) - c.η - K*excess m (E i) - C*loss i
  have hf : T.Fair f := T.sub (T.sub (T.sub h.fair_gain (T.constant c.η))
    (T.mul K h.fair_excess)) (T.mul C h.cost)
  have bound (i : V) (hi : T.terminal i) : f i ≤ envelope m c.level c.width (E i) := by
    obtain ⟨x,hx,e,d⟩ := h.row _ hi
    unfold f
    rw [e]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left d hc) _).trans (le x hx)
  obtain ⟨qv,gv,ev⟩ := at_root m uniform
  have g := h.barrier c hf bound v (qv.symm ▸ c.start)
  unfold f at g
  rw [gv,ev] at g
  apply (div_le_iff₀ pos).mpr
  have e : 4*c.η = r/4 := by
    change 4*(r/16) = r/4
    ring
  linarith only [g, e, c.positive, h.loss_nonneg v]

/-- Realization of the conditional averaging rules for finite trees.
No common bound on the depth across protocols is built into the statement. -/
def finite (T : RingStopping.Tree V) : History V where
  next v w := w ∈ T.children v
  height := T.time
  shorter v w hw := by rw [T.step v w hw]; exact Nat.lt_succ_self _
  Fair := T.Fair
  constant := T.fair_const
  sub hf hg := hf.sub hg
  mul c _ hf := hf.scale c
  select hf _ hv _ high := hf.continue_above hv high

theorem finite_gap (m : Mode) (r : ℝ) (hr : 0 < r) (cap : r ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type u} (T : RingStopping.Tree V) (E : V → Tests) (x : V → Row),
    (∀ z w, T.Fair fun i => E i z w) →
    (∀ i j, j ∈ T.children i → LocalStep m (E i) (E j)) →
    (∀ i, ¬(T.children i).Nonempty → x i ∈ allowed m ∧ E i = leaf m (x i)) →
    ∀ v, (∀ z w, E v z w = r) → δ ≤ T.expect (fun i => defect m (x i)) v := by
  obtain ⟨δ,hd,gap⟩ := uniform_gap.{u} m r hr cap
  refine ⟨δ, hd, ?_⟩
  intro V T E x fair steps rows v root
  refine gap (T := finite T) (E := E) ⟨fair, T.fair_expect _, steps, ?_⟩ v root
  intro i hi
  obtain ⟨hx,e⟩ := rows i hi
  exact ⟨x i, hx, e, (T.at_leaf (fun j => defect m (x j)) i hi).symm.le⟩

end RingGap
