import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A local dial labels purported coherent transfers. A separate memory guesses
the dial. The quantum reductions to the two score budgets are in README.md.
Here we prove the upper envelope with an independence defect, its sharpness
using a finite three-parameter table, and the binary-flag bound.
-/
namespace InterventionDial

variable {q b p e F s z η : ℝ}

/-- s is the active prediction mass, z its part on inactive outcomes.
    The first budget limits score at correctly predicted active labels,
    the second limits score on all active predictions. -/
theorem envelope (hq : q ≤ 1/2) (hb : 0 ≤ b) (hbq : b ≤ q)
    (hz : 0 ≤ z) (hs : s ≤ p + z)
    (correct : F ≤ b*s + e - z + η)
    (active : F ≤ q*s + p - s + z + η) :
    F ≤ b*p + e + η ∧
    (1-q+b)*F ≤ b*p + (1-q)*e + (1-q+b)*η := by
  constructor
  · have := mul_le_mul_of_nonneg_left hs hb
    have small := mul_nonneg (show 0 ≤ 1-b by linarith) hz
    linarith
  · have h1 := mul_le_mul_of_nonneg_left correct (show 0 ≤ 1-q by linarith)
    have h2 := mul_le_mul_of_nonneg_left active hb
    have h3 := mul_nonneg (show 0 ≤ 1-q-b by linarith) hz
    linarith

/-- A separate memory tries to predict just the binary flag. e counts both
    types of error. z counts false positive predictions. -/
theorem binary (hq : q ≤ 1/2) (hz : 0 ≤ z)
    (balance : s = p - e + 2*z)
    (active : F ≤ q*s + e - z + η) :
    F ≤ q*p + (1-q)*e + η := by
  rw [balance] at active
  have := mul_nonneg (show 0 ≤ 1-2*q by linarith) hz
  linarith

theorem perfect (hq : q ≤ 1/2)
    (bound : p ≤ q*p + (1-q)*e + η) :
    (1-q)*(p-e) ≤ η ∧ p ≤ e + 2*max η 0 := by
  constructor
  · linarith
  · by_cases h : p ≤ e
    · linarith [le_max_right η 0]
    · have := mul_nonneg (show 0 ≤ 1/2-q by linarith) (show 0 ≤ p-e by linarith)
      linarith [le_max_left η 0]

/-- Weights for an explicit stationary table. The active predictor has
    mass s. Its extra correctly labelled phase mass is x. The inactive
    predictor contributes y active outcomes in the preserved subspace. -/
def attainable (q b p e F : ℝ) : Prop :=
  ∃ s x y : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ x ∧ x ≤ (q-b)*s ∧
    0 ≤ y ∧ y ≤ q*(1-s) ∧ p = s+y ∧ x+y ≤ e ∧ F = b*s+x+y

theorem construct (hq : q ≤ 1/2) (hb : 0 ≤ b) (hbq : b ≤ q)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (base : b*p ≤ F) (all : F ≤ p) (cap : F ≤ q)
    (first : F ≤ b*p+e) (second : (1-q+b)*F ≤ b*p + (1-q)*e) :
    attainable q b p e F := by
  by_cases h : F ≤ q*p
  · refine ⟨p,F-b*p,0,hp,hp1,sub_nonneg.mpr base,?_,le_rfl,?_,?_,?_,?_⟩
    · linarith
    · exact mul_nonneg (hb.trans hbq) (sub_nonneg.mpr hp1)
    · ring
    · linarith
    · ring
  · have pos : 0 < 1-q := by linarith
    let y := (F - q*p)/(1-q)
    have eq : y*(1-q) = F-q*p := div_mul_cancel₀ _ pos.ne'
    have hy : 0 ≤ y := div_nonneg (by linarith) pos.le
    have hpy : y ≤ p := by
      apply le_of_mul_le_mul_right _ pos
      linarith
    have hsp : 0 ≤ p-y := by linarith
    refine ⟨p-y, (q-b)*(p-y), y, hsp, by linarith,
      mul_nonneg (sub_nonneg.mpr hbq) hsp, le_rfl, hy, ?_, by ring, ?_, ?_⟩
    · linarith
    · apply le_of_mul_le_mul_right _ pos
      have e1 := congrArg (fun t : ℝ => (1-q+b)*t) eq
      dsimp only at e1
      linarith
    · linarith

theorem attained_bounds (hq : q ≤ 1/2) (hb : 0 ≤ b) (hbq : b ≤ q)
    (ha : attainable q b p e F) :
    b*p ≤ F ∧ F ≤ p ∧ F ≤ q ∧ F ≤ b*p+e ∧ (1-q+b)*F ≤ b*p + (1-q)*e := by
  obtain ⟨s,x,y,hs,_,hx,hx',hy,hy',rfl,he,rfl⟩ := ha
  have h1 := mul_nonneg (show 0 ≤ 1-b by linarith) hy
  have h2 := mul_nonneg (show 0 ≤ 1-q by linarith) hs
  have h3 := mul_nonneg hb hy
  have hv := envelope (p := s+y) (s := s) (e := e) (z := 0) (η := 0)
    (F := b*s+x+y) hq hb hbq le_rfl (by linarith) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith [hv.1], by linarith [hv.2]⟩


open Finset
variable {I : Type} [Fintype I]

/-- On the subspace spanned by |jj⟩, the independent state has
    diagonal entries q * w_j and zero off-diagonal entries. This
    computes the weight of its support projector and each flat mode. -/
theorem independent (w : I → ℝ) (q : ℝ) :
    (∑ i, q*w i) = q*(∑ i, w i) ∧
    (∑ i, q*(q*w i)) = (q*q)*(∑ i, w i) := by
  simp [← mul_sum, mul_assoc]

/-- m i j counts predictor i and active label j, f i j is the
    corresponding ideal-mode score. μ and v are the mass and score of
    active labels when the predictor says inactive. z is the mass of
    false activation predictions. Row capacities come from the two
    projections of the independent background. -/
theorem table (m f : I → I → ℝ) (r : I → ℝ) (μ v : ℝ)
    (hq : q ≤ 1/2) (hb : 0 ≤ b) (hbq : b ≤ q)
    (hz : 0 ≤ z) (hμ : 0 ≤ μ) (hv : v ≤ μ)
    (hm : ∀ i j, f i j ≤ m i j)
    (single : ∀ i, f i i ≤ b * r i)
    (rows : ∀ i, ∑ j, f i j ≤ q * r i)
    (miss : v ≤ q * (1 - ∑ i, r i))
    (balances : (∑ i, r i) = (∑ i, ∑ j, m i j) + z)
    (mass : p = (∑ i, ∑ j, m i j) + μ)
    (score : F = (∑ i, ∑ j, f i j) + v)
    (error : e = p - (∑ i, m i i) + z) :
    F ≤ p ∧ F ≤ q ∧ F ≤ b*p+e ∧ (1-q+b)*F ≤ b*p + (1-q)*e := by
  have loss : ∑ i, (m i i - f i i) ≤ ∑ i, ∑ j, (m i j - f i j) := by
    apply sum_le_sum
    intro i _
    exact single_le_sum (f := fun j => m i j - f i j)
      (fun j _ => sub_nonneg.mpr (hm i j)) (mem_univ i)
  simp only [sum_sub_distrib] at loss
  have htotal : (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, m i j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hm i j
  have hdiag : (∑ i, f i i) ≤ b * ∑ i, r i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => single i
  have hactive : (∑ i, ∑ j, f i j) ≤ q * ∑ i, r i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => rows i
  have h := envelope (p := p) (s := ∑ i, r i) (e := e) (z := z) (η := 0)
    (F := F) hq hb hbq hz (by linarith) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by linarith [h.1], by linarith [h.2]⟩

#print axioms independent
#print axioms table

#print axioms envelope
#print axioms binary
#print axioms perfect
#print axioms construct
#print axioms attained_bounds
end InterventionDial
