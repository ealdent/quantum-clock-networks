import TorusCanonicalSingularExact
import TorusQuadraticOuter

/-! The exact real component of the off-diagonal coefficient at two endpoints. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

open AntiWick.Infinite (vacuum vacuum_unit)
variable {v : ↥neutral}

open Real (sinh cos sin exp)
open Pair.Escape (high high_injective)
open Action (transferA transferB alpha beta)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
variable {r k a δ : ℝ} {u : Atlas s c}


private theorem det (x y z w a b : ℂ) (h : a * conj a - b * conj b = 1) :
    y * z - x * w =
      (x*b + y*conj a) * (z*a + w*conj b) -
      (x*a + y*conj b) * (z*b + w*conj a) := by
  linear_combination -(y*z-x*w) * h

theorem transfer_rotor (k r t : ℝ) :
    transferB k r t =
      sendB (1/k) t * sendA (1/k) r * rotor (waveAngle k r - waveAngle k t) -
      sendA (1/k) t * sendB (1/k) r * rotor (waveAngle k t - waveAngle k r) := by
  have h : sendA (1/k) 0 * conj (sendA (1/k) 0) -
      sendB (1/k) 0 * conj (sendB (1/k) 0) = 1 := by
    simp only [sendA,sendB,neg_zero,Real.exp_zero,Complex.ofReal_one,map_add,map_mul,
      map_ofNat,map_sub,map_div₀,map_one,Complex.conj_I,Complex.conj_ofReal]
    ring
  rw [transferB,det _ _ _ _ _ _ h,(splitting k t).2,(splitting k r).1,
    (splitting k t).1,(splitting k r).2,rotor_conj,rotor_conj,sub_eq_add_neg (waveAngle k r),
    sub_eq_add_neg (waveAngle k t),rotor_add,rotor_add]
  ring

private theorem transfer_re_aux (d r t θ : ℝ) :
    (sendB d t * sendA d r * rotor (-θ) - sendA d t * sendB d r * rotor θ).re =
        -sinh (t-r) * cos θ + d / 2 * (exp t + exp r) * sin θ := by
  simp only [sendB,sendA,rotor_form,Real.cos_neg,Real.sin_neg]
  simp [-Complex.ofReal_exp,-Complex.ofReal_cos,-Complex.ofReal_sin,Real.sinh_eq,Real.exp_sub,Real.exp_neg]
  ring

theorem transfer_re (k r t : ℝ) :
    (transferB k r t).re =
      -sinh (t-r) * cos (waveAngle k t - waveAngle k r) +
        (1/k) / 2 * (exp t + exp r) * sin (waveAngle k t - waveAngle k r) := by
  rw [transfer_rotor,← neg_sub (waveAngle k t) (waveAngle k r),transfer_re_aux]


def margin (δ : ℝ) := sinh δ / 4

theorem margin_pos (hd : 0 < δ) : 0 < margin δ :=
  div_pos (Real.sinh_pos_iff.mpr hd) (by norm_num)

theorem transfer_floor (hd : 0 < δ) (hr : |r| ≤ a) (ht : |t| ≤ a)
    (hgap : δ ≤ |t-r|) (hk : exp a / margin δ ≤ |k|)
    (hθ : 1/2 ≤ |cos (waveAngle k t - waveAngle k r)|) :
    margin δ ≤ ‖transferB k r t‖ := by
  have hm := margin_pos hd
  have hp : 0 < |k| := lt_of_lt_of_le (by positivity) hk
  have hv : exp a ≤ margin δ * |k| := (div_le_iff₀' hm).mp hk
  let θ := waveAngle k t - waveAngle k r
  have h₁ : 2 * margin δ ≤ |-sinh (t-r) * cos θ| := by
    rw [abs_mul,abs_neg,Real.abs_sinh]
    exact (show 2 * margin δ = sinh δ * (1/2) by unfold margin; ring).trans_le
      (mul_le_mul (Real.sinh_le_sinh.mpr hgap) hθ (by norm_num)
        (Real.sinh_nonneg_iff.mpr (abs_nonneg _)))
  have h₂ : |(1/k) / 2 * (exp t + exp r) * sin θ| ≤ margin δ := by
    rw [abs_mul,abs_mul,abs_div,abs_div,abs_one,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by positivity : 0 < exp t + exp r)]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one θ)).trans ?_
    rw [div_div,one_div,inv_mul_le_iff₀ (by positivity)]
    have hs := Real.exp_le_exp.mpr ((le_abs_self r).trans hr)
    have hu := Real.exp_le_exp.mpr ((le_abs_self t).trans ht)
    nlinarith only [hs,hu,hv]
  apply le_trans _ (Complex.abs_re_le_norm (transferB k r t))
  rw [transfer_re]
  have h₃ := abs_sub (-sinh (t-r)*cos θ + (1/k) / 2 * (exp t + exp r) * sin θ)
    ((1/k) / 2 * (exp t + exp r) * sin θ)
  rw [add_sub_cancel_right] at h₃
  exact (show margin δ ≤ |-sinh (t-r)*cos θ + (1/k) / 2 * (exp t+exp r)*sin θ| by
    linarith only [h₁,h₂,h₃])

theorem transfer_double (hd : 0 < δ) (hr : |r| ≤ a) (ht : |t| ≤ a)
    (hgap : δ ≤ |t-r|) (hk : exp a / margin δ ≤ |k|) :
    margin δ ≤ ‖transferB k r t‖ ∨ margin δ ≤ ‖transferB (2*k) r t‖ := by
  by_cases h : 1/2 ≤ |cos (waveAngle k t - waveAngle k r)|
  · exact .inl (transfer_floor hd hr ht hgap hk h)
  right
  refine transfer_floor hd hr ht hgap (hk.trans ?_) ?_
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg k]
  rw [show waveAngle (2*k) t - waveAngle (2*k) r =
    2*(waveAngle k t - waveAngle k r) by unfold waveAngle; ring,Real.cos_two_mul]
  refine le_trans ?_ (neg_le_abs _)
  nlinarith [sq_abs (cos (waveAngle k t - waveAngle k r)),
    abs_nonneg (cos (waveAngle k t - waveAngle k r))]

#print axioms transfer_double
#print axioms transfer_rotor
#print axioms transfer_re

end ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
