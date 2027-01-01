import ConeWKBData
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Global regular representatives for the forward volume slab

The energy comparison differentiates on the ambient real line. Replacing
the volume coordinate below 3/4 by a smooth positive coordinate leaves all
equations and initial data on the slab unchanged. -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open KG Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 850000

def safe (t : ℝ) := 1 + Real.smoothTransition (4*t-2) * (t-1)

theorem safe_pos (t : ℝ) : 0 < safe t := by
  unfold safe
  rcases le_or_gt t (1/2) with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4*t-2 ≤ 0)]
    norm_num
  · have hb := Real.smoothTransition.le_one (4*t-2)
    have hn := Real.smoothTransition.nonneg (4*t-2)
    nlinarith [mul_nonneg hn (sub_nonneg.mpr h.le)]

theorem safe_id {t : ℝ} (ht : 3/4 < t) : safe t = t := by
  rw [safe, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*t-2)]
  ring

theorem safe_one {t : ℝ} (ht : 1 ≤ t) : safe t = t := safe_id (by linarith)

theorem safe_c2 : ContDiff ℝ 2 safe := by
  have h : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  unfold safe
  exact contDiff_const.add ((h.comp (f := fun t : ℝ => 4*t-2) (by fun_prop)).mul
    (contDiff_id.sub contDiff_const))

def extend (f : Field) (p : ℝ × ℝ) := f (safe p.1,p.2)

theorem extend_c2 {f : Field} (hf : ContDiffOn ℝ 2 f positive) :
    ContDiff ℝ 2 (extend f) :=
  hf.comp_contDiff (f := fun p : ℝ × ℝ => (safe p.1,p.2))
    ((safe_c2.comp contDiff_fst).prodMk contDiff_snd) (fun p => safe_pos p.1)

variable {t : ℝ}

theorem extend_eq (f : Field) (ht : 1 ≤ t) (x : ℝ) : extend f (t,x) = f (t,x) := by
  simp only [extend,safe_one ht]

theorem extend_dt (f : Field) (ht : 1 ≤ t) (x : ℝ) : dt (extend f) (t,x) = dt f (t,x) :=
  dt_local (r := 3/4) (fun u hu _ => by simp only [extend,safe_id hu]) (by linarith) x

theorem extend_dtt (f : Field) (ht : 1 ≤ t) (x : ℝ) :
    dt (dt (extend f)) (t,x) = dt (dt f) (t,x) :=
  dt_local (r := 3/4) (fun _ hu => dt_local (fun _ hv _ =>
    by simp only [extend,safe_id hv]) hu) (by linarith) x

theorem extend_dxx (f : Field) (ht : 1 ≤ t) (x : ℝ) :
    dx (dx (extend f)) (t,x) = dx (dx f) (t,x) :=
  dx_local (dx_local (extend_eq f ht)) x

def safeA (v t : ℝ) := A v (safe t)

def safeL (κ q : ℝ) (p : ℝ × ℝ) := L κ q (safe p.1,p.2)

theorem safeA_c1 (v : ℝ) : ContDiff ℝ 1 (safeA v) :=
  contDiff_const.div ((safe_c2.of_le (by norm_num)).pow 2)
    (fun t => (pow_pos (safe_pos t) 2).ne')

theorem safeL_c1 (κ q : ℝ) : ContDiff ℝ 1 (safeL κ q) := by
  have h : ContDiff ℝ 1 (fun t => Real.log (safe t)) :=
    (safe_c2.of_le (by norm_num)).log fun t => (safe_pos t).ne'
  have hh : ContDiff ℝ 1 (fun t => inverseArea (safe t)) :=
    ((contDiff_const.mul h).div_const (3:ℝ)).exp
  exact contDiff_const.add ((contDiff_const.mul (hh.comp contDiff_fst)).mul (contDiff_snd.pow 2))

theorem safeA_dec (v : ℝ) (ht : 1 ≤ t) : deriv (safeA v) t ≤ 0 := by
  have he : safeA v =ᶠ[𝓝 t] A v := by
    filter_upwards [lt_mem_nhds (by linarith : 3/4 < t)] with u hu
    exact congrArg (A v) (safe_id hu)
  have hp : 0 < t := zero_lt_one.trans_le ht
  have ha := (hasDerivAt_const t (v^2)).div ((hasDerivAt_id' t).pow 2) (pow_pos hp 2).ne'
  rw [he.deriv_eq]
  change deriv ((fun _ : ℝ => v^2) / (fun x : ℝ => x)^2) t ≤ 0
  rw [ha.deriv]
  simp only [Pi.pow_apply, zero_mul, zero_sub]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem safeL_dec {q : ℝ} (κ : ℝ) (hq : 0 ≤ q) (ht : 1 ≤ t) (x : ℝ) :
    deriv (fun u => safeL κ q (u,x)) t ≤ 0 := by
  have he : (fun u => safeL κ q (u,x)) =ᶠ[𝓝 t] fun u => L κ q (u,x) := by
    filter_upwards [lt_mem_nhds (by linarith : 3/4 < t)] with u hu
    simp only [safeL,safe_id hu]
  have hp : 0 < t := zero_lt_one.trans_le ht
  have h := (((((Real.hasDerivAt_log hp.ne').const_mul (-2)).div_const
    (3:ℝ)).exp.const_mul q).mul_const (x^2)).const_add (κ^2)
  rw [he.deriv_eq]
  unfold L inverseArea
  rw [h.deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by norm_num)))) (sq_nonneg _)

#print axioms extend_c2
#print axioms extend_dtt
#print axioms safeA_dec
#print axioms safeL_dec
end ADM.Cone.Volume.WKB
