import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace MovingGap
open Set MeasureTheory

/- In the derivative along log radius, connection k is anti-Hermitian.
   p is the gravitational part, a function of the scaled mass j.
   ai = -iU†(P+G/r) etc. are encoded by the product-rule inputs. -/
theorem inSolutionFrame {A : Type*} [Ring A] (v u k p j d : A)
    (hc : j*p=p*j) :
    (-(v*(k+p)))*j*u + v*d*u + v*j*((k+p)*u) =
    v*(d+j*k-k*j)*u := by
  have h : v*(j*p)*u = v*(p*j)*u := by rw [hc]
  calc
    _ = v*(d+j*k-k*j)*u + v*(j*p)*u - v*(p*j)*u := by noncomm_ring
    _ = _ := by rw [h]; abel

/-- Phase readout with a covariant projector. A change of frame drops out. -/
theorem basis {A : Type*} [Ring A] (u v d p : A) (h : v*u = 1) :
    v*(u*p*v)*(u*d) = p*d := by
  calc
    _ = (v*u)*p*(v*u)*d := by noncomm_ring
    _ = _ := by rw [h,one_mul,mul_one]

/-- Off-diagonal block equation from differentiating JP=PJ. -/
theorem commutator {A : Type*} [Ring A] (j p d q : A)
    (hd : d*p+j*q=q*j+p*d) :
    j*q-q*j = p*d-d*p := by
  calc
    _ = d*p+j*q-q*j-d*p := by abel
    _ = _ := by rw [hd]; abel

/-- Four projections in a block partition. -/
theorem offDiagonal {A : Type*} [Ring A] (p q : A)
    (hp : p*p=p) (h : q*p+p*q=q) :
    p*q*p=0 ∧ (1-p)*q*(1-p)=0 := by
  have z : p*(q*p+p*q)=p*q := by rw [h]
  have y : p*q*p+p*q=p*q := by
    calc
      _ = p*q*p+p*p*q := by rw [hp]
      _ = p*(q*p+p*q) := by noncomm_ring
      _ = _ := z
  have a := add_right_cancel (show p*q*p+p*q = 0+p*q by rw [y,zero_add])
  refine ⟨a,?_⟩
  calc
    _ = q-(q*p+p*q)+p*q*p := by noncomm_ring
    _ = _ := by rw [a,h]; abel

/-- One entry of the cross-block derivative. All magnitudes are real.
    h is the two-row minor bound of D ≥ 0. -/
theorem entry (g x y d b a c : ℝ) (hg : 0 ≤ g)
    (sep : g ≤ |x-y|) (eq : (x-y)^2*b^2=d^2) (h : d^2 ≤ a*c) :
    g^2 * b^2 ≤ a*c := by
  have hl : g^2 ≤ (x-y)^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hg])
  exact (mul_le_mul_of_nonneg_right hl (sq_nonneg b)).trans (eq.le.trans h)

/-- The cross-block norm bound costs half the trace, even with many modes. -/
theorem blocks {ι κ : Type*} [Fintype ι] [Fintype κ] (g z : ℝ)
    (a : ι → ℝ) (c : κ → ℝ) (b : ι → κ → ℝ)
    (apos : ∀ i, 0 ≤ a i) (cpos : ∀ j, 0 ≤ c j)
    (entries : ∀ i j, g^2*(b i j)^2 ≤ a i*c j)
    (hs : z^2 ≤ ∑ i, ∑ j, (b i j)^2) :
    g*z ≤ ((∑ i, a i)+(∑ j, c j))/2 := by
  have h : g^2 * z^2 ≤ (∑ i, a i)*(∑ j, c j) := by
    apply (mul_le_mul_of_nonneg_left hs (sq_nonneg g)).trans
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => entries i j
  have a0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => apos i
  have c0 : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => cpos j
  nlinarith [sq_nonneg ((∑ i, a i)-(∑ j, c j))]

/-- Integrated gap budget for any differentiable spectral report. T is
    the trace of the scaled shell mass and f is a probability. -/
theorem variation (T D f h : ℝ → ℝ) (a b g : ℝ) (hab : a ≤ b) (hg : 0 ≤ g)
    (t : ∀ x ∈ uIcc a b, HasDerivAt T (D x) x)
    (k : ∀ x ∈ uIcc a b, HasDerivAt f (h x) x)
    (p : IntervalIntegrable D volume a b)
    (q : IntervalIntegrable h volume a b)
    (point : ∀ x ∈ Icc a b, g*|h x| ≤ D x / 2) :
    g*|f b-f a| ≤ (T b-T a)/2 := by
  have l := intervalIntegral.integral_mono_on hab (q.const_mul g) (p.div_const 2)
    (fun x hx => (mul_le_mul_of_nonneg_left (le_abs_self _) hg).trans (point x hx))
  have z := intervalIntegral.integral_mono_on hab (q.neg.const_mul g) (p.div_const 2)
    (fun x hx => (mul_le_mul_of_nonneg_left (neg_le_abs _) hg).trans (point x hx))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_eq_sub_of_hasDerivAt t p,
    intervalIntegral.integral_eq_sub_of_hasDerivAt k q] at l
  simp only [Pi.neg_apply] at z
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt t p,
    intervalIntegral.integral_eq_sub_of_hasDerivAt k q] at z
  rcases le_total 0 (f b-f a) with m|m
  · rwa [abs_of_nonneg m]
  · rwa [abs_of_nonpos m]

theorem readings (T g bias : ℕ → ℝ) (N : ℕ) (e : ℝ)
    (cost : ∀ i, g i * bias i ≤ (T (i+1)-T i)/2)
    (pos : ∀ i, 0 ≤ g i) (info : ∀ i, e ≤ bias i) :
    (∑ i ∈ Finset.range N, g i)*e ≤ (T N - T 0)/2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,add_mul]
    linarith [(mul_le_mul_of_nonneg_left (info n) (pos n)).trans (cost n)]

theorem saturation (g a : ℝ) (h : 0 ≤ a) :
    let d := a*g
    (d*d=(g*a)^2) ∧ g*a=(d+d)/2 ∧ 0 ≤ a := by
  exact ⟨by ring, by ring,h⟩

#print axioms inSolutionFrame
#print axioms basis
#print axioms commutator
#print axioms offDiagonal
#print axioms entry
#print axioms blocks
#print axioms variation
#print axioms readings
#print axioms saturation
end MovingGap
