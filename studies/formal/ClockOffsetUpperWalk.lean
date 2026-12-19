import Formal.ClockOffsetBudget

/-!
Use a second endpoint estimate with a plus sign.
The largest profile bounds every row of the device,
including the three forbidden words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection

theorem plus_identity (u v : X → ℂ) (a b : ℝ) :
    weight ((a:ℂ) • v + (b:ℂ) • u) =
      (a*b+b^2)*weight u + (a*b+a^2)*weight v - a*b*weight (v-u) := by
  apply Complex.ofReal_injective
  rw [← sub_neg_eq_add,← neg_smul,← Complex.ofReal_neg]
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
    ← dot_self,dot_sub_l,dot_sub_r,dot_scale_l,dot_scale_r,Complex.conj_ofReal,Complex.ofReal_neg,map_neg]
  ring

theorem upper_edge (U : Operator X) (h : Isometric U) (u v : X → ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    weight (v-U u) ≤ (1+b/a)*weight u + (1+a/b)*weight v := by
  have w := weight_nn ((a:ℂ) • v + (b:ℂ) • U u)
  rw [plus_identity,h u] at w
  field_simp
  linarith

variable (A B : Family (ZMod d) X) (p : Choice d) (u : Section d X)

theorem initial_bound :
    weight (residual A B p u .initial) ≤ weight (u start) := by
  change weight (removed (initialState A B) (u start)) ≤ _
  rw [removed_mass (initialState A B) _ (signal_unit A B 0 0)]
  exact sub_le_self _ (Complex.normSq_nonneg _)

def allowance := rowCost A B p u + available u true + available u false
set_option maxHeartbeats 500000 in
theorem upper_walk (q : Top) :
    allowance A B p u ≤ q.level * (∑ l, weight (u l)) := by
  have h₁ := upper_edge _ (first_norm A p.1) (u start) (u onlyA) q.root_pos q.side_pos
  have h₂ := upper_edge _ (second_norm B p.2) (u start) (u onlyB) q.root_pos q.side_pos
  have h₃ := upper_edge _ (first_norm A p.1) (u onlyB) (u both) q.side_pos q.join_pos
  have h₄ := upper_edge _ (second_norm B p.2) (u onlyA) (u both) q.side_pos q.join_pos
  have h₅ := upper_edge _ (write_norm (offsets A B)) (u both) (u stored) q.join_pos q.end_pos
  have f (l) := mul_le_mul_of_nonneg_right (show 3 ≤ q.level by linarith [q.low]) (weight_nn (u l))
  have g := initial_bound A B p u
  rw [allowance,rowCost,rules_sum,available,available,flags_sum,flags_sum,flags_sum]
  simp only [residual,ready,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false,
    show start.1 = false from rfl,show start.2.1 = false from rfl,
    show onlyA.1 = true from rfl,show onlyA.2.1 = false from rfl,
    show onlyB.1 = false from rfl,show onlyB.2.1 = true from rfl,
    show both.1 = true from rfl,show both.2.1 = true from rfl,
    show stored.1 = true from rfl,show stored.2.1 = true from rfl] at g ⊢
  linarith only [g,h₁,h₂,h₃,h₄,h₅,f (false,false,true),f (false,true,true),f (true,false,true),
    weight_nn (u (false,true,true)),weight_nn (u (true,false,true)),
    congrArg (· * weight (u start)) q.root_id,congrArg (· * weight (u onlyA)) q.side_id,
    congrArg (· * weight (u onlyB)) q.side_id,congrArg (· * weight (u both)) q.join_id,
    congrArg (· * weight (u stored)) q.end_id]

end ClockNetwork.Offset
