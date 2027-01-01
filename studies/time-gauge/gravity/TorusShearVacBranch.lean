import TorusShearVacConstraint

/-! # Explicit two-real-variable vacuum branch on the diagonal homogeneous mode -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {S : Finset Site} {c s r x y : ℝ}

/-- Write a/κ for the unknown dimensionless isotropic correction and p=y/κ. -/
def qa (x : ℝ) := 2*x^2-3/2
def qb (x p : ℝ) := 2*x*p - 3*Real.sqrt (1-x^2)
def qc (x p : ℝ) := 2*p^2 - 2*x*p*Real.sqrt (1-x^2)
def root (x p : ℝ) :=
  (-qb x p - Real.sqrt ((qb x p)^2 - 4*qa x*qc x p)) / (2*qa x)

def reduced (c r x y : ℝ) :=
  c/2 * G x y (coupling c r * root x (y / coupling c r))

theorem root_flip (x p : ℝ) : root (-x) (-p) = root x p := by
  simp [root,qa,qb,qc]

theorem reduced_flip (c r x y : ℝ) : reduced c r (-x) (-y) = reduced c r x y := by
  rw [reduced,reduced,neg_div,root_flip]
  simp [G]

theorem root_axis (p : ℝ) : root 0 p = Real.sqrt (1+(4/3)*p^2) - 1 := by
  have he : (-3:ℝ)^2 - 4*(-3/2)*(2*p^2) = 3^2 * (1+(4/3)*p^2) := by ring
  have ha : qa 0 = -3/2 := by norm_num [qa]
  have hb : qb 0 p = -3 := by simp [qb]
  have hd : qc 0 p = 2*p^2 := by simp [qc]
  rw [root,ha,hb,hd,he,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  ring

private theorem select_root {x p t : ℝ} (ha : qa x < 0)
    (hd : 2*qa x*t+qb x p < 0)
    (he : qa x*t^2 + qb x p*t + qc x p = 0) :
    t = root x p := by
  have h : (qb x p)^2 - 4*qa x*qc x p = (-(2*qa x*t + qb x p))^2 := by
    linear_combination -4*qa x*he
  rw [root,h,Real.sqrt_sq (neg_nonneg.mpr hd.le),eq_div_iff (mul_ne_zero (by norm_num) ha.ne)]
  ring

variable (u : TorusModuli.Chart S s c)
variable (h : Inside s u.t (line S r x y))

include h in
theorem volume_axis : eval 0 (g (u.core (line S r x y))).v = Real.sqrt (1-x^2) := by
  have hv := congrArg (eval (0 : Point)) (g_square (u.core (line S r x y)))
  rw [map_mul,← sq,line_metric u h,det_blocks] at hv
  rw [← hv,Real.sqrt_sq (g_positive _ _).le]

include h in
theorem dimensionless :
    qa x * (tracePart u r x y/coupling c r)^2 +
    qb x (y/coupling c r) * (tracePart u r x y/coupling c r) +
    qc x (y/coupling c r) = 0 := by
  have he := unsquared u h
  rw [volume_axis u h,K,G] at he
  unfold qa qb qc
  have hk := coupling_ne u.branch r
  field_simp
  linear_combination 2*he

theorem trace_vanish (hu : Inside s u.t ((r,0,0) : Input S)) :
    tracePart u r 0 0 = 0 := by
  let v := Classical.choice (LatticeChart.chart_exists S r u.branch)
  have hv := v.near.self_of_nhds
  have he : u.H (r,0,0) = 0 := (u.H_embed v hu hv).trans (v.zero_H hv)
  rw [tracePart_eq,line_zero,he]
  ring

theorem line_cont (S : Finset Site) (r : ℝ) :
    Continuous (fun p : ℝ × ℝ => line S r p.1 p.2) := by
  have hs : Continuous shear := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0
    · subst i; simp [shear]; fun_prop
    · simp [shear,hi]; exact continuous_const
  exact continuous_const.prodMk
    (((hs.comp continuous_fst).prodMk continuous_const).prodMk
      ((hs.comp continuous_snd).prodMk continuous_const))

theorem near_root (hu : Inside s u.t ((r,0,0) : Input S)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, tracePart u r p.1 p.2 =
      coupling c r * root p.1 (p.2/coupling c r) := by
  have ht : Tendsto (fun p : ℝ × ℝ => line S r p.1 p.2) (𝓝 0) (𝓝 (r,0,0)) :=
    by simpa using (line_cont S r).tendsto 0
  have hh : ContinuousAt (fun p : ℝ × ℝ => u.H (line S r p.1 p.2)) 0 :=
    by
      rw [ContinuousAt,show line S r (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2 = (r,0,0) from line_zero S r]
      exact (u.analytic_at hu).continuousAt.tendsto.comp ht
  have hc : ContinuousAt (fun p : ℝ × ℝ => tracePart u r p.1 p.2) 0 := by
    simp only [tracePart_eq]
    exact ((continuousAt_const.mul hh).sub
      ((continuousAt_const.mul continuousAt_fst).mul continuousAt_snd)).div_const _
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 0, qa p.1 < 0 :=
    (show ContinuousAt (fun p : ℝ × ℝ => qa p.1) 0 by unfold qa; fun_prop).eventually
      (gt_mem_nhds (by norm_num [qa]))
  have hd : ContinuousAt (fun p : ℝ × ℝ =>
      2*qa p.1*(tracePart u r p.1 p.2/coupling c r)+qb p.1 (p.2/coupling c r)) 0 := by
    unfold qa qb
    exact (ContinuousAt.mul (by fun_prop) (hc.div_const _)).add (by fun_prop)
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      2*qa p.1*(tracePart u r p.1 p.2/coupling c r)+qb p.1 (p.2/coupling c r) < 0 :=
    hd.eventually (gt_mem_nhds (by norm_num [trace_vanish u hu,qb]))
  filter_upwards [ht.eventually hu.nhds,ha,hs] with p hp haf hdf
  rw [← select_root haf hdf (dimensionless u hp),mul_div_cancel₀ _ (coupling_ne u.branch r)]

theorem reduced_germ (hu : Inside s u.t ((r,0,0) : Input S)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, u.H (line S r p.1 p.2) = reduced c r p.1 p.2 := by
  filter_upwards [near_root u hu] with p hp
  rw [chart_H,hp,reduced]

#print axioms root_axis
#print axioms dimensionless
#print axioms near_root
#print axioms reduced_germ

end ADM.Quantum.TorusShearVac
