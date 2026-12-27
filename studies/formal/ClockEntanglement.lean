import Formal.ClockChannel
import Formal.ClockRoute

/-!
The local vacuum flag is retained. A simple entanglement witness
is nonpositive on every finite mixture of product states. The actual
receiver and the input reference have a strictly positive value in
the unconditional state, including all events where delivery fails.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Carrier
open Token Relation

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

open scoped ComplexConjugate

abbrev Output := Bool → Option Bool → Bool → Option Bool → ℂ

def witness (ρ : Output) : ℝ :=
  2 * (ρ false (some false) true (some true)).re -
    (ρ false (some true) false (some true)).re -
    (ρ true (some false) true (some false)).re

/-- Probability weights may be absorbed into either factor. -/
def Separable (ρ : Output) : Prop :=
  ∃ (m : ℕ) (u : Fin m → Bool → ℂ) (v : Fin m → Option Bool → ℂ),
    ∀ a r b s, ρ a r b s = ∑ k, (u k a * v k r) * conj (u k b * v k s)

omit [DecidableEq V] in
theorem scalar_witness (a b c d : ℂ) :
    2 * (a*c * conj (b*d)).re ≤ (a*d * conj (a*d)).re + (b*c * conj (b*c)).re := by
  have h := Complex.re_le_norm (a*c * conj (b*d))
  rw [norm_mul,RCLike.norm_conj, norm_mul, norm_mul] at h
  rw [Complex.mul_conj,Complex.mul_conj,Complex.ofReal_re,Complex.ofReal_re,
    ← Complex.sq_norm,← Complex.sq_norm,norm_mul,norm_mul]
  linarith [sq_nonneg (‖a‖*‖d‖ - ‖b‖*‖c‖)]

omit [DecidableEq V] in
theorem separable_bound {ρ : Output} (sep : Separable ρ) : witness ρ ≤ 0 := by
  obtain ⟨m,u,v,e⟩ := sep
  simp only [witness,e,Complex.re_sum,mul_sum,← sum_sub_distrib]
  apply sum_nonpos
  intro k _
  linarith [scalar_witness (u k false) (u k true) (v k (some false)) (v k (some true))]

def pair (a s : Bool) : ℂ := if a = s then (Real.sqrt (1/2) : ℝ) else 0

omit [DecidableEq V] in
theorem pair_unit : (∑ a, weight (pair a)) = 1 := by
  simp [weight,pair,Complex.normSq_ofReal,← sq]
  norm_num

variable [Fintype V] [Fintype B] {i j : V}

theorem detected (L : Lane V i j) (f : Policy G B) :
    witness (reduced L f pair) = success L f := by
  unfold witness
  rw [success_entry,success_entry,success_entry]
  have e : (Real.sqrt (1/2) : ℝ) * Real.sqrt (1/2) = 1/2 := by
    rw [← sq,Real.sq_sqrt (by norm_num)]
  simp only [pair,if_pos,if_neg,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,
    map_zero,mul_zero,Complex.conj_ofReal,← Complex.ofReal_mul,e,Complex.ofReal_re,Complex.zero_re]
  ring

theorem entangled (L : Lane V i j) (f : Policy G B) (p : 0 < success L f) :
    ¬ Separable (reduced L f pair) := by
  intro h
  exact p.not_ge ((detected L f).symm.trans_le (separable_bound h))

omit [DecidableEq V] [Fintype V] in
theorem distant_pair {n : ℕ} [NeZero n] [Fact (2 < n)] {a b : ZMod n}
    (f : Policy (Circle.graph n) B) (e : a ≠ b) (short : Circle.pos a b ≤ Circle.pos b a) :
    1/28 ≤ witness (reduced (Circle.lane a b) f pair) ∧
    ¬ Separable (reduced (Circle.lane a b) f pair) := by
  have s := Circle.shorter_route f e short
  exact ⟨s.trans_eq (detected (Circle.lane a b) f).symm,entangled _ _ (lt_of_lt_of_le (by norm_num) s)⟩

end ClockNetwork.Carrier
