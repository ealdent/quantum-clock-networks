import ModularTime.AreaHistoryModulus

/-! Uniform finite window comparison from the radius and half-angle
of the transported references. The C¹ expansion is an analytic input. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Real Finset Cov
set_option maxHeartbeats 1450000

variable {I : Type*} [Fintype I] {w : I → ℝ}
variable {J N : ℕ} {d D c C p M : ℝ}

structure Window (I : Type*) (J : ℕ) (d D c C : ℝ) where
  t : I → ℝ
  r : ℕ → I → ℝ
  x : ℕ → I → ℝ
  diam : ∀ a b, (t a-t b)^2 ≤ D
  pos : 0 < c
  low : ∀ j, J ≤ j → ∀ a, c*(j:ℝ)^(-d) ≤ r j a
  high : ∀ j, J ≤ j → ∀ a, r j a ≤ C*(j:ℝ)^(-d)
  small : ∀ j, J ≤ j → ∀ a b, r j a + r j b ≤ 1
  radial : ∀ j, J ≤ j → ∀ a b,
    (c*(j:ℝ)^(-d)*(t a-t b))^2 ≤ (r j a-r j b)^2 ∧
    (r j a-r j b)^2 ≤ (C*(j:ℝ)^(-d)*(t a-t b))^2
  phase : ∀ j, J ≤ j → ∀ a b,
    (x j a-x j b-(j:ℝ)*(t a-t b))^2 ≤ (t a-t b)^2

namespace Window
variable (U : Window I J d D c C)

def A (j : ℕ) (a : I) := polar (U.r j a) (U.x j a)

theorem coeff {j : ℕ} (hj : 0 < j) (p d : ℝ) :
    (j:ℝ)^(p-2*d) = (j:ℝ)^p * ((j:ℝ)^(-d))^2 := by
  have h : 0 < (j:ℝ) := by positivity
  rw [show p-2*d = p+2*(-d) by ring,Real.rpow_add h,two_mul,Real.rpow_add h,sq]

omit [Fintype I] in
theorem mode (hJ : 0 < J) {j : ℕ} (hj : J ≤ j) (a b : I) (p : ℝ) :
    c^2/4*(j:ℝ)^(p-2*d)*wave |U.t a-U.t b| j ≤
       (j:ℝ)^p*(U.A j a).loss (U.A j b) ∧
    (j:ℝ)^p*(U.A j a).loss (U.A j b) ≤
       (9*C^2)*(j:ℝ)^(p-2*d)*wave |U.t a-U.t b| j := by
  have hh := phase_price (mul_nonneg U.pos.le (by positivity))
    (U.low j hj a) (U.low j hj b) (U.high j hj a) (U.high j hj b) (U.small j hj a b)
    (U.radial j hj a b).1 (U.radial j hj a b).2 _ (U.phase j hj a b)
  have he : wave |U.t a-U.t b| j = (U.t a-U.t b)^2 + sin (j*(U.t a-U.t b))^2 := by
    unfold wave
    rw [sq_abs]
    rcases le_total 0 (U.t a-U.t b) with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mul_neg,Real.sin_neg,neg_sq]
  rw [he,coeff (hJ.trans_le hj)]
  unfold A
  have hp : 0 ≤ (j:ℝ)^p := by positivity
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hh.1 hp],
    by linarith only [mul_le_mul_of_nonneg_left hh.2 hp]⟩

def modulus (w : I → ℝ) (N : ℕ) (p : ℝ) :=
  pairMean w (fun a b => band (p-2*d) J N (kernel |U.t a-U.t b|))

def least (w : I → ℝ) (N : ℕ) (p : ℝ) :=
  band p J N (fun j => base w (U.A j))

theorem bound (hJ : 0 < J) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hm : ∀ j ∈ Icc J N, mass w (U.A j) ≤ M) (p : ℝ) :
    (c^2/4)*U.modulus w N p ≤ charge (p-2*d) J*((M+1)*U.least w N p) ∧
    2*U.least w N p ≤ 9*C^2*(2+D)*U.modulus w N p := by
  have he (a b : I) := pair_band (J:=J) (N:=N) (p:=p) (D:=D) (b:=p-2*d) hJ
    (abs_nonneg (U.t a-U.t b)) (by rw [sq_abs];exact U.diam a b)
    (by positivity : 0 ≤ c^2/4) (by positivity : 0 ≤ 9*C^2)
    (fun j => (U.A j a).loss (U.A j b))
    (fun j hj => (U.mode hJ (mem_Icc.mp hj).1 a b p).1)
    (fun j hj => (U.mode hJ (mem_Icc.mp hj).1 a b p).2)
  have h1 := mean_mono hw (fun a b => (he a b).1)
  have h2 := mean_mono hw (fun a b => (he a b).2)
  rw [mean_mul,mean_mul,mean_band] at h1
  rw [mean_mul,mean_band] at h2
  have h3 := floor_band hw hs U.A (fun _ _ => polar_ground _ _) hm p
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left h3.2 (by unfold charge; positivity)),h3.1.trans h2⟩

end Window
end ModularTime.Gowdy.History
