import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Dilation-free probes. All derivatives are with respect to the
   affine fraction, not a parameter ordering two configurations. -/
noncomputable section
open MeasureTheory Set
namespace Focus

/-- The test has no endpoint or charge terms. H is the sampling profile,
    J its first derivative, B its second. P is the dilaton and D its slope. -/
theorem interior (P D T H J B : ℝ → ℝ)
    (hp : ∀ x ∈ uIcc 0 1, HasDerivAt P (D x) x)
    (hd : ∀ x ∈ uIcc 0 1, HasDerivAt D (-T x) x)
    (hh : ∀ x ∈ uIcc 0 1, HasDerivAt H (J x) x)
    (hj : ∀ x ∈ uIcc 0 1, HasDerivAt J (B x) x)
    (h0 : H 0 = 0) (h1 : H 1 = 0) (j0 : J 0 = 0) (j1 : J 1 = 0)
    (it : IntervalIntegrable (fun x => H x * T x) volume 0 1)
    (ib : IntervalIntegrable (fun x => B x * P x) volume 0 1) :
    -(∫ x in (0:ℝ)..1, B x * P x) = ∫ x in (0:ℝ)..1, H x * T x := by
  have h : ∀ x ∈ uIcc 0 1, HasDerivAt (fun y => J y * P y - H y * D y)
      (B x * P x + H x * T x) x := by
    intro x hx
    have t := ((hj x hx).mul (hp x hx)).sub ((hh x hx).mul (hd x hx))
    convert t using 1
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt h (ib.add it)
  rw [intervalIntegral.integral_add ib it, h0,h1,j0,j1] at he
  linarith

/-- A probe with compactly supported first two derivatives and zero
    values and slopes at the ends is insensitive to any affine term. -/
theorem affine (b c : ℝ) (H J B : ℝ → ℝ)
    (hh : ∀ x ∈ uIcc 0 1, HasDerivAt H (J x) x)
    (hj : ∀ x ∈ uIcc 0 1, HasDerivAt J (B x) x)
    (h0 : H 0 = 0) (h1 : H 1 = 0) (j0 : J 0 = 0) (j1 : J 1 = 0)
    (ib : IntervalIntegrable (fun x => B x * (b*x+c)) volume 0 1) :
    (∫ x in (0:ℝ)..1, B x * (b*x+c)) = 0 := by
  have hp : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun y => b*y+c) b x := by
    intro x _
    simpa using (((hasDerivAt_id' x).const_mul b).add_const c)
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun _ => b) (-(0:ℝ)) x := by
    intro x _
    simpa using hasDerivAt_const x b
  have it : IntervalIntegrable (fun x => H x * (0:ℝ)) volume 0 1 := by simp
  have h := interior (fun x => b*x+c) (fun _ => b) (fun _ => 0) H J B
    hp hd hh hj h0 h1 j0 j1 it ib
  simpa using h

/-- Pointwise current shift identity prior to smearing. -/
theorem shift (h j f a : ℝ) :
    (h*(j+a*f)^2 + h*(j-a*f)^2)/2 = h*j^2 + a^2*(h*f^2) := by ring

/-- Markov bounds for the reference and reflected branch. W is the
    separation of the signal centers and M and N the centered moments. -/
theorem threshold (W M N p q : ℝ) (pos : 0 < W)
    (falseYes : p*(W^2/4) ≤ M) (miss : (1-q)*(W^2/4) ≤ N) :
    3/4-(M+N)/W^2 ≤ ((1-p)+(p+q)/2)/2 := by
  have h : 0 < W^2 := sq_pos_of_pos pos
  rw [sub_le_comm, le_div_iff₀ h]
  linarith

theorem reflected (a x y : ℝ) :
    (x + a*y)^2 ≤ 2*x^2 + 2*a^2*y^2 := by
  nlinarith only [sq_nonneg (x-a*y)]

theorem budget (a M N C D p q : ℝ)
    (pos : 0 < a)
    (falseYes : p*((a^2)^2/4) ≤ M) (miss : (1-q)*((a^2)^2/4) ≤ N)
    (mom : N ≤ 2*C + 2*a^2*D)
    (cal : M+2*C+2*a^2*D ≤ (a^2)^2/10) :
    13/20 ≤ ((1-p)+(p+q)/2)/2 := by
  have h := threshold (a^2) M N p q (sq_pos_of_pos pos) falseYes miss
  have h1 : (M+N)/(a^2)^2 ≤ 1/10 := by
    rw [div_le_iff₀ (sq_pos_of_pos (sq_pos_of_pos pos))]
    linarith
  linarith

#print axioms interior
#print axioms affine
#print axioms shift
#print axioms reflected
#print axioms threshold
#print axioms budget
end Focus
