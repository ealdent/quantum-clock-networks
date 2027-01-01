import GowdyUV

/-! # Exact equation behind the second-order position signal

P and C are the two scaled covariances in the evolved vacuum, relative
to the vacuum variance. A rotating linear combination eliminates their
fast motion. The additional sine term integrates the slowly varying
potential by parts once. -/
noncomputable section
namespace ADM.Gowdy.Signal
open Real UV
set_option maxHeartbeats 1000000

def cross (M : Step) := M.a*M.c+M.b*M.d
def P (k s t : ℝ) := (scaled k s t).position
def C (k s t : ℝ) := cross (scaled k s t)
def A (t : ℝ) := 1/(8*t^2)
def phase (k t u : ℝ) := 2*k*(t-u)
def evenPart (k s u : ℝ) := k^2*(P k s u - 1)+A u
def oddPart (k s u : ℝ) := k^2*C k s u - 1/(8*k*u^3)
def rotated (k s t u : ℝ) := evenPart k s u * cos (phase k t u) +
  oddPart k s u * sin (phase k t u)
def errorRate (k s u : ℝ) :=
  4*k^3*‖(scaled k s u).beta‖^2 - k*(P k s u - 1)/(4*u^2) + 3/(8*k*u^4)

variable {k s t u : ℝ}

theorem P_deriv (hk : 0 < k) (s : ℝ) (hu : 0 < u) :
    HasDerivAt (P k s) (2*k*C k s u) u := by
  convert ((y_deriv_k (launch k s 1 0) hk hu).pow 2).add
    ((y_deriv_k (launch k s 0 1) hk hu).pow 2) using 1
  simp only [C,cross,scaled,Nat.cast_ofNat,Nat.reduceSub,pow_one]; ring

theorem C_deriv (hk : 0 < k) (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (C k s) (-2*k*(P k s u-1) + 4*k*‖(scaled k s u).beta‖^2 -
      P k s u / (4*k*u^2)) u := by
  have h (f : Mode k) := (y_deriv_k f hk hu).mul (v_deriv f hk hu)
  convert (h (launch k s 1 0)).add (h (launch k s 0 1)) using 1
  have he := (scaled k s u).beta_energy
  rw [scaled_det hk hs hu] at he
  rw [show 4*k*‖(scaled k s u).beta‖^2 = k*(4*‖(scaled k s u).beta‖^2) by ring,he]
  dsimp only [P,scaled,Step.position]
  ring

theorem even_deriv (hk : 0 < k) (s : ℝ) (hu : 0 < u) :
    HasDerivAt (evenPart k s) (2*k*oddPart k s u) u := by
  have h := (hasDerivAt_const u (1:ℝ)).div (((hasDerivAt_id' u).pow 2).const_mul 8)
    (by change 8*u^2 ≠ 0; positivity)
  convert (((P_deriv hk s hu).sub_const 1).const_mul (k^2)).add h using 1
  simp only [oddPart,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem odd_deriv (hk : 0 < k) (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (oddPart k s) (-2*k*evenPart k s u + errorRate k s u) u := by
  have h := (hasDerivAt_const u (1:ℝ)).div (((hasDerivAt_id' u).pow 3).const_mul (8*k))
    (by change 8*k*u^3 ≠ 0; positivity)
  convert ((C_deriv hk hs hu).const_mul (k^2)).sub h using 1
  simp only [evenPart,errorRate,A,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  ring

theorem rotated_deriv (hk : 0 < k) (hs : 0 < s) (t : ℝ) (hu : 0 < u) :
    HasDerivAt (rotated k s t) (errorRate k s u * sin (phase k t u)) u := by
  have h := ((hasDerivAt_id' u).const_sub t).const_mul (2*k)
  convert ((even_deriv hk s hu).mul h.cos).add ((odd_deriv hk hs hu).mul h.sin) using 1
  unfold phase
  ring

#print axioms P_deriv
#print axioms C_deriv
#print axioms even_deriv
#print axioms odd_deriv
#print axioms rotated_deriv
end ADM.Gowdy.Signal
