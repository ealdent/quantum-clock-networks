import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Bounds for a local report on the spin archive. Scalar variables
   are normalized squared operator components or real inner products. -/
noncomputable section
open Finset
namespace ArchiveReport

theorem leak {I : Type} [Fintype I] (w attenuation : I → ℝ)
    (uses : I → Bool) (eta : ℝ)
    (pos : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (bound : ∀ i, attenuation i ^ 2 ≤ if uses i then eta^2 else 1) :
    (1-eta^2)*(1-(∑ i, if uses i then 0 else w i)) ≤
    1-∑ i, w i * (attenuation i)^2 := by
  have h : ∀ i, (1-eta^2)*(w i - (if uses i then 0 else w i)) ≤
      w i - w i * (attenuation i)^2 := by
    intro i
    have k := mul_le_mul_of_nonneg_left (bound i) (pos i)
    cases v : uses i <;> simp [v] at k ⊢ <;> nlinarith
  have q := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, mass] at q
  exact q

/-- Arbitrary fresh workspace. a,b are the weights on I,Z for the
    tested qubit, r is the combined X,Y weight. -/
theorem unrestricted (a b c r g s : ℝ)
    (hr : 0 ≤ r) (hg : 0 ≤ g) (hs : 0 ≤ s)
    (comp : a+b+r=1) (cs : c^2 ≤ a*b) (signal : g ≤ 2*c+r)
    (rad : s^2 = 1-g^2) : (1-s)/2 ≤ 1-a := by
  by_cases h : a ≤ 1/2
  · linarith
  have u : 2*c ≤ a+b := by
    have h1 : 0 < a := by linarith
    by_contra! bad
    nlinarith only [mul_lt_mul_of_pos_left bad h1, cs, sq_nonneg (a-c)]
  have t : 0 ≤ 4*a-4*c-r := by linarith
  have h1 : (2*c+r)^2 ≤ 4*a*(1-a) := by
    nlinarith only [mul_nonneg hr t, cs, congrArg (fun z => z*a) comp]
  have h2 : g^2 ≤ (2*c+r)^2 := by nlinarith
  by_contra! bad
  nlinarith [mul_pos (show 0 < 2*a-1-s by linarith) (show 0 < 2*a-1+s by linarith)]

/-- Binary overlap bound controls the two diagonal blocks of the
    memory unitary. No fidelity or trace-norm lemma is assumed here. -/
theorem rowOverlap (l p q u v : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : p ≤ l) (hb : q ≤ l)
    (cs : u^2 ≤ p*q) (ct : v^2 ≤ (l-p)*(l-q)) :
    (u+v)^2+(p-q)^2 ≤ l^2 := by
  have h1 : (2*u*v)^2 ≤ 4*(p*(l-p))*(q*(l-q)) := by
    have a := mul_le_mul cs ct (sq_nonneg v) (mul_nonneg hp hq)
    nlinarith only [a]
  have h2 : 2*u*v ≤ p*(l-p)+q*(l-q) := by
    have a := mul_nonneg hp (sub_nonneg.mpr ha)
    have b := mul_nonneg hq (sub_nonneg.mpr hb)
    by_contra! bad
    have h := mul_pos (sub_pos.mpr bad) (show 0 < 2*u*v+(p*(l-p)+q*(l-q)) by linarith)
    nlinarith only [h1,h,sq_nonneg (p*(l-p)-q*(l-q))]
  nlinarith only [cs,ct,h2]

/-- No blank anywhere. g is the fractional bias passed by the old
    memory. l=1-t is the weight of the two diagonal blocks. -/
theorem mixed (a g s l z : ℝ)
    (hs : 0 ≤ s) (hl : 0 ≤ l) (room : l ≤ 1-g/2)
    (rows : z^2+(g/2)^2 ≤ l^2) (rad : s^2=1-g)
    (identityWeight : a = (l+z)/2) : (2+g-2*s)/4 ≤ 1-a := by
  have h : l^2 ≤ (1-g/2)^2 := by nlinarith
  have k : z ≤ s := by nlinarith
  linarith

theorem paid (eta a cost L : ℝ) (contract : eta^2 ≤ 1)
    (h : cost ≤ 1-a) (leakage : (1-eta^2)*(1-a) ≤ L) :
    (1-eta^2)*cost ≤ L :=
  (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr contract)).trans leakage

theorem partialExchange (c s : ℝ) (h : c^2+s^2=1) :
    1-((1+c)/2)^2=(2+s^2-2*c)/4 := by nlinarith

theorem weak (x y : ℝ) (norm : x^2+y^2=1) :
    (x^2-y^2)^2=1-(2*x*y)^2 ∧ (1-(x^2-y^2))/2=1-x^2 := by
  constructor
  · nlinarith only [congrArg (fun a => a^2) norm]
  · linarith

#print axioms leak
#print axioms unrestricted
#print axioms rowOverlap
#print axioms mixed
#print axioms paid
#print axioms partialExchange
#print axioms weak
end ArchiveReport
