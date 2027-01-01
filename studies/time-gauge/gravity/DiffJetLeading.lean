import DiffJetThree
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Extracting leading coefficients of the periodic shear examples -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

namespace Sharp

theorem leading (n : ℕ) {r : ℝ → ℝ} (hr : ContDiffAt ℝ ω r 0) :
    iteratedDeriv n (fun t => t^n * r t) 0 = (n.factorial : ℝ) * r 0 := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    let q := fun t => (n+1:ℕ) * r t + t * deriv r t
    have hd : ContDiffAt ℝ ω (deriv r) 0 :=
      (hr.fderiv_right le_top).clm_apply contDiffAt_const
    have hq : ContDiffAt ℝ ω q 0 :=
      (contDiffAt_const.mul hr).add (contDiffAt_id.mul hd)
    have he : deriv (fun t => t^(n+1) * r t) =ᶠ[𝓝 0] (fun t => t^n * q t) := by
      filter_upwards [hr.eventually (by simp)] with t ht
      have h := ((hasDerivAt_id t).fun_pow (n+1)).fun_mul
        (ht.differentiableAt le_top).hasDerivAt
      change deriv (fun z => id z^(n+1) * r z) t = _
      rw [h.deriv]
      simp only [q,id_eq,Nat.add_sub_cancel]
      ring
    rw [iteratedDeriv_succ',iteratedDeriv_eq_iteratedFDeriv,
      (he.iteratedFDeriv ℝ n).eq_of_nhds,← iteratedDeriv_eq_iteratedFDeriv,ih hq]
    simp only [q,Nat.factorial_succ,zero_mul,add_zero,Nat.cast_mul]
    ring

theorem lower {n m : ℕ} (hn : n < m) {r : ℝ → ℝ} (hr : ContDiffAt ℝ ω r 0) :
    iteratedDeriv n (fun t => t^m * r t) 0 = 0 := by
  have e : (fun t => t^m * r t) = (fun t => t^n * (t^(m-n) * r t)) := by
    funext t
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hn.le]
  rw [e,leading n (r := fun t => t^(m-n) * r t) ((contDiffAt_id.pow (m-n)).mul hr),zero_pow (by omega : m-n ≠ 0),
    zero_mul,mul_zero]

def sinc := dslope Real.sin 0

theorem sinc_smooth : ContDiffAt ℝ ω sinc 0 :=
  Real.analyticAt_sin.hasFPowerSeriesAt.has_fpower_series_dslope_fslope.analyticAt.contDiffAt

theorem sin_split (x : ℝ) : Real.sin x = x * sinc x := by
  simpa only [sub_zero,smul_eq_mul,Real.sin_zero,sinc] using (sub_smul_dslope Real.sin 0 x).symm

theorem sinc_zero : sinc 0 = 1 := by
  rw [sinc,dslope_same,Real.deriv_sin,Real.cos_zero]

theorem quartic_lower {n : ℕ} (hn : n < 4) :
    iteratedDeriv n (fun t : ℝ => Real.sin t ^ 4) 0 = 0 := by
  have e : (fun t : ℝ => Real.sin t ^ 4) = fun t => t^4 * (sinc t)^4 := by
    funext t
    rw [sin_split,mul_pow]
  rw [e]
  exact lower hn (sinc_smooth.pow _)

theorem mixed_lower {n : ℕ} (hn : n < 5) (a b : ℝ) :
    iteratedDeriv n (fun t : ℝ => Real.sin (t*a)^4 * Real.sin (t*b)) 0 = 0 := by
  let q := fun t => (a * sinc (t*a))^4 * (b * sinc (t*b))
  have hs (c : ℝ) : ContDiffAt ℝ ω (fun t : ℝ => sinc (t*c)) 0 := by
    have hc : ContDiffAt ℝ ω sinc ((0:ℝ)*c) := by rw [zero_mul]; exact sinc_smooth
    exact hc.comp 0 (f := fun t => t*c) (contDiffAt_id.mul contDiffAt_const)
  have hq : ContDiffAt ℝ ω q 0 :=
    ((contDiffAt_const.mul (hs a)).pow _).mul (contDiffAt_const.mul (hs b))
  have e : (fun t : ℝ => Real.sin (t*a)^4 * Real.sin (t*b)) = (fun t => t^5 * q t) := by
    funext t
    rw [sin_split,sin_split (t*b)]
    unfold q
    ring
  rw [e]
  exact lower hn hq

theorem mixed_eighth (a : ℝ) :
    iteratedDeriv 8 (fun t : ℝ => Real.sin t ^ 4 * Real.sin (a * Real.sin t ^ 4)) 0 =
      (8 : ℕ).factorial * a := by
  let q := fun t => a * (sinc t)^8 * sinc (a * Real.sin t ^ 4)
  have h : ContDiffAt ℝ ω sinc (a * Real.sin 0 ^ 4) := by simpa using sinc_smooth
  have hq : ContDiffAt ℝ ω q 0 :=
    (contDiffAt_const.mul (sinc_smooth.pow 8)).mul
      (h.comp 0 (f := fun t => a * Real.sin t ^ 4) (contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.pow 4)))
  have e : (fun t : ℝ => Real.sin t ^ 4 * Real.sin (a * Real.sin t ^ 4)) =
      (fun t => t^8 * q t) := by
    funext t
    rw [sin_split (a * Real.sin t ^ 4)]
    unfold q
    rw [sin_split t]
    ring
  rw [e,leading 8 hq]
  simp [q,sinc_zero]

#print axioms leading
#print axioms mixed_lower
#print axioms mixed_eighth
end Sharp
end Three
end ADM.DiffJet
