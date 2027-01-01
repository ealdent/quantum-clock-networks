import TorusMovingShiftEstimate

/-! # A first-order quadratic bound on the full shift remainder

Only C¹ bounds on the shift and the inverse metric are needed.
The scalar constraint input specifies the principal scalar-curvature
variation modulo a bounded tensor times the momentum and an L² error.
No transverse condition on X or momentum constraint on B is needed.
-/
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

/-- Uniform estimate at one pair of smooth configurations. -/
theorem shift_bound (hk : 1 ≤ K)
    (hj : ∀ x, Cap x (g z).b K) (dj : ∀ x r, Cap x (dT chart r (g z).b) K)
    (ha : ∀ x, Cap x A K) (da : ∀ x r, Cap x (dT chart r A) K)
    (hy : ∀ x k, |eval x (Y k)| ≤ ε)
    (dy : ∀ x r k, |eval x (chart.d r (Y k))| ≤ ε)
    (hB : U + gaugePart z f = B)
    (hr : L (LinearRic (g z).b X - pair A B) ≤ K*(W (grad chart f) + M U + H1 X)) :
    |avg (pair B (lie chart Y X))| ≤
      32768*K^3*ε*(W (grad chart f) + M U + H1 X)^2 := by
  have gj (i j : I) : Bound True ((g z).b i j) K :=
    ⟨fun x => hj x i j,fun _ x r => dj x r i j⟩
  have ga (i j : I) : Bound True (A i j) K :=
    ⟨fun x => ha x i j,fun _ x r => da x r i j⟩
  have gy (k : I) : Bound True (Y k) ε :=
    ⟨fun x => hy x k,fun _ x r => dy x r k⟩
  have hv := Shift.controlled hk gy f X U
  have hd := Shift.corrector hk gj ga gy hB hr
  have hK : 0 ≤ K := zero_le_one.trans hk
  have he := (gy 0).nonneg
  have hp : 0 ≤ K^3*ε*(W (grad chart f)+M U+H1 X)^2 := by positivity
  rw [← hB,add_pair,map_add]
  exact (abs_add_le _ _).trans ((add_le_add hv hd).trans (by linarith only [hp]))

/-- Specialization using the actual trace reduction from the gauge construction. -/
theorem shift_reduce (hk : 1 ≤ K)
    (hj : ∀ x, Cap x (g z).b K) (dj : ∀ x r, Cap x (dT chart r (g z).b) K)
    (ha : ∀ x, Cap x A K) (da : ∀ x r, Cap x (dT chart r A) K)
    (hy : ∀ x k, |eval x (Y k)| ≤ ε)
    (dy : ∀ x r k, |eval x (chart.d r (Y k))| ≤ ε)
    (hr : L (LinearRic (g z).b X - pair A B) ≤ K*H1 X) (f : R) :
    |avg (pair B (lie chart Y X))| ≤ 32768*K^3*ε*
      (W (grad chart f) + M (TorusStaticKin.reduce (g z).b B f) + H1 X)^2 := by
  apply shift_bound hk hj dj ha da hy dy (gauge_split z B f)
  exact hr.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg (W_nonneg _) (M_nonneg _))) (zero_le_one.trans hk))

#print axioms shift_bound
#print axioms shift_reduce
#print axioms shift_secant

end ADM.Quantum.Motion.Moving
