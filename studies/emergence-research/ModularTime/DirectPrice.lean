import ModularTime.ExchangeCost

/-! Entropy minimization in the logical two-qubit state. The variables
R,A,B,S are the four diagonal weights of the product of marginals. -/
namespace ModularTime.Coordination
open Real
noncomputable section

variable {A B R S r a b s w v t u M : ℝ}

private theorem two {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (h : z^2 = x*y) :
    2*z ≤ x+y := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (x-y)]

theorem logical_bound (hR : 0 < R) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B)
    (prod : A*B = R*S) (total : R+A+B+S = 1) (ht : 0 < t)
    (hu : 0 ≤ u) (cost : exp u ≤ cosh t) :
    (R+S)*exp u + peak A B t ≤ (cosh t + exp u)/2 := by
  have a := two hA hB (geometric hA hB)
  have b := two hR hS ((geometric hA hB).trans prod)
  have d := mul_le_mul_of_nonneg_left (half ht) (sub_nonneg.mpr a)
  have e := mul_nonneg (sub_nonneg.mpr cost) (sub_nonneg.mpr b)
  have f := mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hu)) (sub_nonneg.mpr a)
  linarith only [d,e,f,peak_bound hA hB ht,
    congrArg (fun y => y*cosh t) total,congrArg (fun y => y*exp u) total]

def information (r a b s w R A B S : ℝ) :=
  rel r R + block a b w A B + rel s S

theorem free_energy (hr : 0 ≤ r) (hs : 0 ≤ s) (sum : r+a+b+s = 1)
    (hw : 0 ≤ w) (square : w^2 = (a-b)^2+v^2) (ha : w ≤ a+b)
    (hR : 0 < R) (hS : 0 < S) (hM : 0 < M)
    (norm : (R+S)*exp u + peak A B t ≤ M) :
    v*t+(r+s)*u-log M ≤ information r a b s w R A B S := by
  unfold information
  have z := (div_le_one hM).mpr norm
  rw [add_div, add_mul, add_div] at z
  linarith only [z, single hr hR hM u, single hs hS hM u, exchange (A := A) (B := B) hw square ha hM t,
    sum,congrArg (fun y => y*log M) sum]

/-- The dual bound for an arbitrary product diagonal reference.
For u positive its application to separable inputs also uses r+s ≥ v. -/
theorem direct (hr : 0 ≤ r) (hs : 0 ≤ s) (sum : r+a+b+s = 1)
    (hw : 0 ≤ w) (square : w^2 = (a-b)^2+v^2) (ha : w ≤ a+b)
    (hR : 0 < R) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B)
    (prod : A*B = R*S) (total : R+A+B+S = 1) (ht : 0 < t)
    (hu : 0 ≤ u) (cost : exp u ≤ cosh t) :
    v*t+(r+s)*u-log ((cosh t + exp u)/2) ≤ information r a b s w R A B S :=
  free_energy hr hs sum hw square ha hR hS (half_pos (add_pos (cosh_pos _) (exp_pos _)))
    (logical_bound hR hS hA hB prod total ht hu cost)

def binary (v : ℝ) := (en (1+v)+en (1-v))/2

private theorem value (hv : 0 < v) (h : v < 1) :
    let t := log ((1+v)/(1-v))
    v*t-log ((cosh t + 1)/2) = 2*binary v := by
  have a : 0 < 1+v := by linarith
  have b : 0 < 1-v := by linarith
  have z : (cosh (log ((1+v)/(1-v)))+1)/2 = ((1+v)*(1-v))⁻¹ := by
    rw [cosh_eq, exp_neg, exp_log (div_pos a b)]
    field_simp
    ring
  dsimp only
  rw [z, log_inv, log_mul a.ne' b.ne', log_div a.ne' b.ne']
  unfold binary en
  ring

theorem unrestricted (hr : 0 ≤ r) (hs : 0 ≤ s) (sum : r+a+b+s = 1)
    (hw : 0 ≤ w) (square : w^2 = (a-b)^2+v^2) (ha : w ≤ a+b)
    (hR : 0 < R) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B)
    (prod : A*B = R*S) (total : R+A+B+S = 1) (hv : 0 < v) (h : v < 1) :
    2*binary v ≤ information r a b s w R A B S := by
  have ht := log_pos ((one_lt_div (show 0 < 1-v by linarith)).mpr
    (show 1-v < 1+v by linarith))
  have b := direct hr hs sum hw square ha hR hS hA hB prod total ht (le_refl 0)
    (by rw [exp_zero]; exact one_le_cosh _)
  rw [exp_zero, mul_zero, add_zero] at b
  rw [← value hv h]
  exact b

end
end ModularTime.Coordination
