import TorusMovingShiftBase

/-! # Transfer of the two derivatives between scalar factors

Three integrations by parts turn the dangerous spatial transport term
into a scalar curvature source and errors of order at most one. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusStaticKin (lap hess correction)
open TorusLapse (Cap)
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z z' : Q} {J J' : Tensor R} {a a' b : R} {ε δ m : ℝ}
variable {X B B' U A : Tensor R} {Y Y' : Vec R} {f y : R} {K : ℝ}
open Corrector (Bound)

namespace Shift

private theorem once (a f h : R) (i j k : I) :
    avg (a * hess f i j * chart.d k h) =
      -avg (chart.d i a * chart.d j f * chart.d k h)
      - avg (a * chart.d j f * hess h i k) := by
  have e := LatticeGauge.parts i (a * chart.d k h) (chart.d j f)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_mul,map_add] at e
  rw [show a * hess f i j * chart.d k h =
      a * chart.d k h * chart.d i (chart.d j f) by
        change a * chart.d i (chart.d j f) * chart.d k h = _
        ring,e]
  simp only [hess,jac,grad,mul_comm,mul_left_comm]
  ring

theorem flip (a f h : R) (i j k : I) :
    avg (a * hess f i j * chart.d k h) + avg (a * chart.d k f * hess h i j) =
      -avg (chart.d i a * chart.d j f * chart.d k h)
      + avg (chart.d k a * chart.d j f * chart.d i h)
      - avg (chart.d j a * chart.d k f * chart.d i h) := by
  have e (b u : R) (p q t : I) :
      a * chart.d t u * hess b p q = a * hess b q p * chart.d t u := by
    have eq : hess b p q = hess b q p := chart.commute p q b
    rw [eq]
    ring
  rw [once a f h i j k,e h f i k j,once a h f k i j,
    e f h k j i,once a f h j k i,
    show hess h j i = hess h i j from chart.commute j i h]
  simp only [mul_comm,mul_left_comm]
  ring

theorem flip_bound (ha : ∀ x r, |eval x (chart.d r a)| ≤ m) (f : R)
    (X : Tensor R) (i j k l r : I) :
    |avg (a * hess f k l * chart.d r (X i j)) +
      avg (a * chart.d r f * hess (X i j) k l)| ≤
        3*m*W (grad chart f)*H1 X := by
  have hm := (abs_nonneg _).trans (ha 0 0)
  have b (p q t : I) :
      |avg (chart.d p a * chart.d q f * chart.d t (X i j))| ≤
        m*W (grad chart f)*H1 X :=
    (L_cs _ _).trans (mul_le_mul (mul_entry (fun x => ha x p) (L_d f q))
      (d_entry X i j t) (L_nonneg _) (mul_nonneg hm (W_nonneg _)))
  rw [flip]
  have h₁ := abs_le.mp (b k l r)
  have h₂ := abs_le.mp (b r l k)
  have h₃ := abs_le.mp (b l r k)
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

#print axioms flip
#print axioms flip_bound

end Shift

end ADM.Quantum.Motion.Moving
