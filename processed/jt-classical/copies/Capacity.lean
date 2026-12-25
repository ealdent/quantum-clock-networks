import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The eigenvalue distribution p and final microscopic diagonal y are
   related by overlap probabilities a. q is a product comparison law.
   The proof is indifferent to the choice of coordinates on gravity. -/
noncomputable section
open Real
namespace CopyCapacity

theorem tangent (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x * log y + x ≤ x * log x + y := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne', mul_sub x (y / x), mul_div_cancel₀ y hx.ne'] at h
  linarith

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

theorem weighted (a : Ω → Ω → ℝ) (f : Ω → ℝ)
    (h : ∀ x, ∑ i, a i x = 1) :
    ∑ i, ∑ x, a i x * f x = ∑ x, f x := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul,h,one_mul]

/-- Spectral entropy controls the cross entropy of *any* report basis. -/
theorem gibbs (p y q : Ω → ℝ) (a : Ω → Ω → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ x, 0 < q x)
    (pn : ∑ i, p i = 1) (qn : ∑ x, q x = 1)
    (ha : ∀ i x, 0 ≤ a i x) (hr : ∀ i, ∑ x, a i x = 1)
    (hc : ∀ x, ∑ i, a i x = 1)
    (mix : ∀ x, ∑ i, a i x * p i = y x) :
    ∑ x, y x * log (q x) ≤ ∑ i, p i * log (p i) := by
  have aux (i : Ω) :
      (∑ x, a i x * p i * log (q x)) + p i ≤
        p i * log (p i) + ∑ x, a i x * q x := by
    have b := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
      mul_le_mul_of_nonneg_left (tangent _ _ (hp i) (hq x)) (ha i x))
    simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, hr,
      one_mul] at b
    exact b
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, weighted a q hc,
    qn, pn, Finset.sum_comm] at b
  simp_rw [← Finset.sum_mul, mix] at b
  exact (add_le_add_iff_right _).mp b

def cost (e : ℝ) := log 2 + e * log e + (1-e)*log (1-e)

theorem sumCost (y q : Ω → ℝ) (D : ℝ) (err : I → Ω → ℝ) (e : I → ℝ)
    (yn : ∑ x, y x = 1)
    (mean : ∀ i, ∑ x, y x * err i x = e i)
    (factor : ∀ x, log (q x) = -log D +
      ∑ i, (log 2 + err i x * log (e i) + (1-err i x)*log (1-e i))) :
    ∑ i, cost (e i) = log D + ∑ x, y x * log (q x) := by
  have term (i : I) : (∑ x, y x * (log 2 + err i x * log (e i) +
      (1-err i x)*log (1-e i))) = cost (e i) := by
    simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
      yn, mean, mul_sub, mul_one, Finset.sum_sub_distrib, yn, mean, one_mul]
    rfl
  simp_rw [factor, mul_add (y _), Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, yn, one_mul]
  rw [Finset.sum_comm]
  simp_rw [term]
  ring

/-- Source deficits in nats. All fragments can be jointly correlated. -/
theorem bill (p y q : Ω → ℝ) (D : ℝ) (err : I → Ω → ℝ) (e : I → ℝ)
    (yn : ∑ x, y x = 1) (mean : ∀ i, ∑ x, y x * err i x = e i)
    (factor : ∀ x, log (q x) = -log D +
      ∑ i, (log 2 + err i x * log (e i) + (1-err i x)*log (1-e i)))
    (g : ∑ x, y x * log (q x) ≤ ∑ i, p i * log (p i)) :
    ∑ i, cost (e i) ≤ log D + ∑ i, p i * log (p i) := by
  rw [sumCost y q D err e yn mean factor]
  exact add_le_add le_rfl g

/-- A positive lower spectral bound survives arbitrary changes of basis. -/
theorem floor_preserved (p a : Ω → ℝ) (m : ℝ)
    (h : ∀ i, m ≤ p i) (ha : ∀ i, 0 ≤ a i) (hn : ∑ i, a i = 1) :
    m ≤ ∑ i, a i * p i := by
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (ha i))
  rwa [← Finset.sum_mul,hn,one_mul] at z

omit [Fintype Ω] in
/-- The whole disagreement subspace has unavoidable probability. -/
theorem support (p : Ω → ℝ) (bad : Finset Ω) (m : ℝ)
    (h : ∀ i, m ≤ p i) : (bad.card:ℝ)*m ≤ ∑ i ∈ bad, p i := by
  simpa using Finset.sum_le_sum (s := bad) (fun i _ => h i)

/-- A spectrum in [(1-r)/D,(1+r)/D] limits the sum of sign agreements. -/
theorem aggregate (p z : Ω → ℝ) (r : ℝ)
    (h : ∀ i, |p i-1| ≤ r) (hz : ∑ i, z i = 0) :
    ∑ i, p i * z i ≤ r * ∑ i, |z i| := by
  have a (i : Ω) : p i * z i - z i ≤ r*|z i| := by
    have q := mul_le_mul_of_nonneg_right (h i) (abs_nonneg (z i))
    rw [← abs_mul,sub_mul,one_mul] at q
    exact (le_abs_self _).trans q
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => a i)
  rwa [Finset.sum_sub_distrib,hz,sub_zero,← Finset.mul_sum] at b

#print axioms tangent
#print axioms weighted
#print axioms gibbs
#print axioms sumCost
#print axioms bill
#print axioms floor_preserved
#print axioms support
#print axioms aggregate
end CopyCapacity
