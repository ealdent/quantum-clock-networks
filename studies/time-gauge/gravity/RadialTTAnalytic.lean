import RadialTTRotate

/-! # Analyticity makes one real-time orbit determine the full radial equation -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

open Flow
variable {c : ℝ} {F : ℂ → ℂ}

theorem path_injective (hc : c ≠ 0) : Function.Injective (path c) := by
  intro t u h
  have hn := rate_ne hc
  have ht := Complex.ofReal_ne_zero.mpr (size_pos c t).ne'
  have hu := Complex.ofReal_ne_zero.mpr (size_pos c u).ne'
  unfold path point at h
  rw [div_eq_div_iff (mul_ne_zero hn ht) (mul_ne_zero hn hu)] at h
  have e := mul_left_cancel₀ hn (mul_left_cancel₀ Complex.I_ne_zero h)
  exact (mul_left_cancel₀ (show hubble c ≠ 0 from Complex.ofReal_ne_zero.mp hn)
    (Real.exp_injective (Complex.ofReal_injective e))).symm

theorem analytic_radial (k : ℝ) (hf : AnalyticOnNhd ℂ F univ) :
    AnalyticOnNhd ℂ (radial k F) univ := by
  intro z hz
  exact ((analyticAt_id.mul (hf.deriv.deriv z hz)).sub
    (analyticAt_const.mul (hf.deriv z hz))).sub
    ((analyticAt_const.mul analyticAt_id).mul (hf z hz))

theorem canonical_global (hc : c ≠ 0) (hf : AnalyticOnNhd ℂ F univ) :
    Canonical c k F ↔ ∀ z, radial k F z = 0 := by
  rw [canonical_iff hc hf]
  constructor
  · intro h
    have t : Tendsto (path c) (𝓝[≠] 0) (𝓝[≠] (path c 0)) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨(path_rate hc 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr using
        (path_injective hc).ne (show r ≠ 0 from hr)
    have e : radial k F = fun _ => 0 :=
      (analytic_radial k hf).eq_of_frequently_eq (fun _ _ => analyticAt_const)
        (t.frequently (Eventually.of_forall h).frequently)
    simp only [e,forall_const]
  · exact fun h t => h (path c t)

theorem radial_profile (k : ℝ) (z : ℂ) : radial k (profile k) z = 0 := by
  have h : deriv (profile k) = fun w => -(k:ℂ)^2*w*Complex.exp (-k*w) :=
    funext fun w => (profile_rate k w).deriv
  have e := ((hasDerivAt_id' z).const_mul (-(k:ℂ)^2)).mul
    ((hasDerivAt_id' z).const_mul (-(k:ℂ))).cexp
  rw [radial,h,profile]
  erw [e.deriv]
  ring

theorem canonical_profile (hc : c ≠ 0) (k : ℝ) : Canonical c k (profile k) :=
  (canonical_global hc (analytic k)).mpr (radial_profile k)

#print axioms path_injective
#print axioms canonical_global
#print axioms canonical_profile

end ADM.Quantum.HJ.RadialTT
