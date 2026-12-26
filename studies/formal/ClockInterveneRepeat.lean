import Formal.ClockInterveneClassification

/-! Finite outcome probabilities. An independent repetition is a
property of the target source. No such promise will be required for
a stationary explanation being tested. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
structure Prob [Fintype A] (p : A → ℝ) : Prop where
  pos : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

theorem positive_trace [Fintype A] {ρ F : Table A} (s : State ρ) (h : Positive F) :
    0 ≤ (weight ρ F).re := by
  have e : Positive (fun i j => F j i) := by
    obtain ⟨J,inst,v,t⟩ := h
    refine ⟨J,inst,fun i a => conj (v i a),?_⟩
    intro i j
    simp only [t,starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨J,inst,v,k⟩ := times_pos s.gram e
  have y : weight ρ F = ∑ a, (∑ i, v i a) * conj (∑ i, v i a) := by
    simp only [weight,show ∀ i j, ρ i j * F j i = ∑ a, v i a * conj (v j a) from k,
      map_sum,sum_mul,mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  rw [y,re_sum]
  exact sum_nonneg fun _ _ => by rw [mul_conj,ofReal_re]; exact normSq_nonneg _

def signs [Fintype A] [Fintype B] (ρ : Table (A × B)) (P : Table A) (Q : Table B)
    (x : Pair) := (weight ρ (reports P Q x.1 x.2)).re

theorem law [Fintype A] [Fintype B] {H : A → ℝ} {K : B → ℝ}
    {ρ : Table (A × B)} (s : State ρ) {P : Table A} {Q : Table B}
    (a : Available H P) (b : Available K Q) : Prob (signs ρ P Q) := by
  have h := joint_report a b
  refine ⟨fun _ => positive_trace s (h.pos _ _),?_⟩
  simp only [signs,Fintype.sum_prod_type,Fintype.sum_bool]
  linarith [Pulse.normalization s h]

theorem extracted [Fintype A] [Fintype B] (ρ : Table (A × B)) (P : Table A) (Q : Table B) :
    agree ρ P Q = signs ρ P Q (false,false) + signs ρ P Q (true,true) := by
  rw [agree,Pulse.aligned,Pulse.split_weight,add_re]
  rfl

def joint [Fintype A] (f : A → B → ℝ) (v : A → B) := ∏ i, f i (v i)
variable [Fintype A] [Fintype B]

variable [DecidableEq A]

theorem joint_valid {f : A → B → ℝ} (h : ∀ i, Prob (f i)) : Prob (joint f) := by
  refine ⟨fun _ => prod_nonneg fun i _ => (h i).pos _,?_⟩
  rw [show (∑ v, joint f v) = ∏ i, (∑ y, f i y) from (Fintype.prod_sum f).symm]
  simp [fun i => (h i).total]

theorem component {f : A → B → ℝ} (h : ∀ i, Prob (f i)) (i : A) (y : B) :
    ∑ v : A → B, (if v i = y then joint f v else 0) = f i y := by
  let g (j : A) (z : B) := if j = i then (if z = y then f j z else 0) else f j z
  calc
    _ = ∑ v : A → B, ∏ j, g j (v j) := by
      refine sum_congr rfl fun v _ => ?_
      by_cases z : v i = y
      · rw [if_pos z,joint]
        refine prod_congr rfl fun j _ => ?_
        by_cases q : j = i <;> simp [g,q,z]
      rw [if_neg z]
      exact (prod_eq_zero (mem_univ i) (by simp [g,z])).symm
    _ = ∏ j, ∑ z, g j z := (Fintype.prod_sum g).symm
    _ = _ := by
      rw [prod_eq_single i]
      · simp [g]
      · intro j _ w
        simp [g,w,(h j).total]
      simp

theorem joint_ne {f g : A → B → ℝ} (s : ∀ i, Prob (f i)) (u : ∀ i, Prob (g i))
    {i : A} (h : f i ≠ g i) : joint f ≠ joint g := by
  intro z
  apply h
  funext y
  rw [← component s i y,z,component u]
end Decision

end ClockNetwork.Intervene.Visibility
