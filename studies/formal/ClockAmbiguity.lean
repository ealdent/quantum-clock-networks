import Formal.ClockInference

/-!
Bound ambiguity on an edge at distance k by 2⁻ᵏ for a single
sample of all inputs. The comparison keeps the entire visible output
word. There is no need to know the root when testing candidates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Circle Hands

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def segment (d : Bool) (t : ZMod n) (h : ℕ) :=
  univ.filter (fun i => ticks d t i < h)

omit [Fact (2 < n)] in
theorem segment_size (d : Bool) (t : ZMod n) (h : ℕ) (lo : h ≤ n) :
    (segment d t h).card = h := by
  refine Eq.trans ?_ (less n h lo)
  rw [segment,card_filter]
  apply Fintype.sum_equiv (axis d t)
  intro j; rw [measure_eq]

def μ (p : ZMod n → Bool) := Complex.normSq (init (fair _) p)

def risk (P : (ZMod n → Bool) → Prop) : ℝ :=
  ∑ p, if P p then μ p else 0

omit [Fact (2 < n)] in
theorem constant_risk (S : Finset (ZMod n)) (b : Bool) :
    risk (fun p => ∀ i ∈ S, p i = b) = (1/2:ℝ)^S.card := by
  rw [← cylinder S (fun _ => b)]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> rfl

omit [Fact (2 < n)] in
theorem two_cases (P : (ZMod n → Bool) → Prop) (S : Finset (ZMod n))
    (h : ∀ p, P p → ∃ b, ∀ i ∈ S, p i = b) :
    risk P ≤ 2*(1/2:ℝ)^S.card := by
  rw [two_mul]
  conv_rhs => lhs; rw [← constant_risk S false]
  conv_rhs => rhs; rw [← constant_risk S true]
  unfold risk; rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have k : 0 ≤ μ p := Complex.normSq_nonneg _
  by_cases e : P p
  · obtain ⟨r,u⟩ := h p e
    cases r <;> rw [if_pos e,if_pos u] <;> split <;> linarith
  rw [if_neg e]; split_ifs <;> linarith

variable (z : Pattern (graph n))

def uncertain (d : Bool) (j : ZMod n) (p : ZMod n → Bool) :=
  sees z.val.2 j (prev d j) ∧
    candidate p (sent (history (track n) z p)) j (prev d j)

theorem implies_constant (d : Bool) (j : ZMod n) (p : ZMod n → Bool)
    (h : uncertain z d j p) :
    ∀ i ∈ segment d z.val.1 (ticks d z.val.1 j + 1), p i = p j := by
  obtain ⟨s,u,y,v,m,a⟩ := h
  have r := ((shape (track n) z p).2 _ _).mpr s
  intro i h
  exact same_run d (legal ..) v m r a i (Nat.le_of_lt_succ (mem_filter.mp h).2)

theorem ambiguity (d : Bool) (j : ZMod n) :
    risk (uncertain z d j) ≤
      if ticks d z.val.1 j = 0 then 0 else (1/2:ℝ)^ticks d z.val.1 j := by
  split
  next h =>
    have e : z.val.1 = j := by
      apply (axis d z.val.1).injective
      exact Fin.ext (by rw [measure_eq,measure_eq,h,ticks_self])
    have p (a) : ¬uncertain z d j a :=
      fun k => k.1 (by rw [← e]; exact z.property.empty _)
    simp [risk,p]
  have a : ticks d z.val.1 j < n := by unfold ticks; split <;> exact pos_lt ..
  have b := two_cases (uncertain z d j) _ (fun p h => ⟨p j,implies_constant z d j p h⟩)
  rw [segment_size _ _ _ a,pow_succ] at b
  linarith

omit [Fact (2 < n)] in
theorem summed_bound (t : ZMod n) (d : Bool) :
    (∑ j, if ticks d t j = 0 then 0 else (1/2:ℝ)^ticks d t j) < 1 := by
  let g (i : ℕ) : ℝ := if i = 0 then 0 else (1/2:ℝ)^i
  have e : (∑ j, if ticks d t j = 0 then 0 else (1/2:ℝ)^ticks d t j) =
      ∑ i : Fin n, g i.val := by
    apply Fintype.sum_equiv (axis d t)
    intro j; rw [measure_eq]
  rw [e,Fin.sum_univ_eq_sum_range]
  have r (k : ℕ) : ∑ i ∈ range (k+1), g i = 1 - (1/2:ℝ)^k := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      rw [sum_range_succ,ih,show g (k+1) = (1/2:ℝ)^(k+1) by simp [g],pow_succ]
      ring
  have k := r (n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n from NeZero.one_le)] at k
  rw [k]; exact sub_lt_self _ (by positivity)

def disputed (p : ZMod n → Bool) :=
  ∑ d : Bool, ∑ j, if uncertain z d j p then (1:ℝ) else 0

theorem two_arrows : (∑ p, μ p * disputed z p) < 2 := by
  have b (d) : (∑ j, risk (uncertain z d j)) < 1 :=
    lt_of_le_of_lt (sum_le_sum fun _ _ => ambiguity z d _) (summed_bound z.val.1 d)
  have e : (∑ p, μ p * disputed z p) = ∑ d, ∑ j, risk (uncertain z d j) := by
    simp only [disputed,risk,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [e,Fintype.sum_bool]; linarith [b true,b false]

end ClockNetwork.Records
