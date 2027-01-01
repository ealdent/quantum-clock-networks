import TorusSaturationBase

/-! # Direction remains continuous at the outer plateau, away from a zero vector -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Saturation
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

variable {a : ℝ} {X : Type} {F : Filter X} {t m x : X → ℝ} {k v : ℝ}

theorem radial_outer (ha : 0 < a) {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (ho : a^2 ≤ t^2 * m) (x : ℝ) :
    radial a (t^2*m) (t*x) = a/2 * x / Real.sqrt m := by
  have hs := Real.sqrt_pos.mpr hm
  have h : 1/2 ≤ t^2*m/a^2 := (le_div_iff₀ (pow_pos ha _)).mpr (by nlinarith)
  have e : 4 * (t^2*m/a^2) = (2*t*Real.sqrt m/a)^2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt hm.le]
    ring
  rw [radial,factor,outer h,e,Real.sqrt_sq (by positivity)]
  field_simp

theorem radial_limit (ha : 0 < a) (hk : 0 < k) (ht : Tendsto t F atTop)
    (hm : Tendsto m F (𝓝 (k^2))) (hx : Tendsto x F (𝓝 (k*v))) :
    Tendsto (fun y => radial a ((t y)^2*m y) (t y*x y)) F (𝓝 (a/2*v)) := by
  have he : Tendsto (fun y => (t y)^2 * m y) F atTop := by
    simp_rw [pow_two]
    exact (ht.atTop_mul_atTop₀ ht).atTop_mul_pos (pow_pos hk 2) hm
  have hc : Tendsto (fun y => a/2 * x y / Real.sqrt (m y)) F (𝓝 (a/2*v)) := by
    have h := ((tendsto_const_nhds (x:=a/2)).mul hx).div hm.sqrt
      (Real.sqrt_pos.mpr (pow_pos hk _)).ne'
    rw [Real.sqrt_sq hk.le,show a / 2 * (k * v) / k = a/2 * v by field_simp] at h
    exact h
  refine hc.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),he.eventually (eventually_ge_atTop (a^2)),
    hm.eventually (lt_mem_nhds (pow_pos hk 2))] with y hy hy' hmy
  exact (radial_outer ha hmy hy hy' _).symm

theorem single_limit (ha : 0 < a) (hk : 0 < k) (ht : Tendsto t F atTop)
    (hx : Tendsto x F (𝓝 k)) :
    Tendsto (fun y => single a (t y * x y)) F (𝓝 (single a (a/2))) := by
  have e : single a (a/2) = a/2 := identity_on ha (by ring_nf; exact le_rfl) _
  rw [e]
  simp only [single,mul_pow]
  simpa only [mul_one] using radial_limit (v:=1) ha hk ht (hx.pow 2)
    (show Tendsto x F (𝓝 (k*1)) by simpa only [mul_one] using hx)

theorem length_scale (r : ℝ) (e : Plane) :
    sqLength (r • e) = r^2 * sqLength e := by
  simp only [sqLength,Pi.smul_apply,smul_eq_mul,mul_pow,mul_add]

theorem pair_limit (ha : 0 < a) (hk : 0 < k) (ht : Tendsto t F atTop)
    {f : X → Plane} {e : Plane} (he : sqLength e = 1)
    (hf : Tendsto f F (𝓝 (k • e))) (j : Fin 2) :
    Tendsto (fun y => pair a (t y • f y) j) F (𝓝 (pair a ((a/2) • e) j)) := by
  have hc : Continuous sqLength := by unfold sqLength; fun_prop
  have hm := (hc.tendsto _).comp hf
  rw [length_scale,he,mul_one] at hm
  have hh : sqLength ((a/2) • e) ≤ a^2/4 := by rw [length_scale,he]; linarith
  rw [pair,identity_on ha hh,Pi.smul_apply,smul_eq_mul]
  simp only [pair,length_scale,Pi.smul_apply,smul_eq_mul]
  exact radial_limit ha hk ht hm ((tendsto_pi_nhds.mp hf) j)

#print axioms radial_limit
#print axioms single_limit
#print axioms pair_limit

end ADM.Quantum.TorusAtlas.Clip.Saturation
