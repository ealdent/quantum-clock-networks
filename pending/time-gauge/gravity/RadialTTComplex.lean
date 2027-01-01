import RadialTTRegular
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Uniqueness of analytic continuation and of the continued normal response -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

def profile (k : ℝ) (z : ℂ) := (1+k*z)*Complex.exp (-k*z)

theorem analytic (k : ℝ) : AnalyticOnNhd ℂ (profile k) univ := by
  intro z _
  have h : AnalyticAt ℂ (fun w : ℂ => k * w) z :=
    analyticAt_const.mul analyticAt_id
  have e : AnalyticAt ℂ (fun w : ℂ => -(k:ℂ) * w) z :=
    analyticAt_const.mul analyticAt_id
  exact (analyticAt_const.add h).mul e.cexp

theorem on_real (k r : ℝ) : profile k r = (U k r : ℂ) := by
  simp [profile,U,Complex.ofReal_exp]

/-- Entire continuation is required of the regular solution, not of its
logarithmic derivative. That derivative has poles. -/
def Extension (k : ℝ) (F : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ F univ ∧
    ∃ f : ℝ → ℝ, Dirichlet k 1 f ∧ ∀ r : ℝ, 0 < r → F r = (f r : ℂ)

theorem extension_iff (hk : 0 < k) {F : ℂ → ℂ} : Extension k F ↔ F = profile k := by
  constructor
  · rintro ⟨h,g,d,e⟩
    apply h.eq_of_frequently_eq (z₀ := 0) (analytic k)
    have t : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
    apply t.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [e r hr,unique hk d r hr,one_mul,on_real]
  · rintro rfl
    exact ⟨analytic k,U k,unit_dirichlet hk,fun r _ => on_real k r⟩

theorem profile_rate (k : ℝ) (z : ℂ) :
    HasDerivAt (profile k) (-(k:ℂ)^2*z*Complex.exp (-k*z)) z := by
  have h := (hasDerivAt_id' z).const_mul (k:ℂ)
  have e := ((hasDerivAt_id' z).const_mul (-(k:ℂ))).cexp
  convert (h.const_add 1).mul e using 1
  ring

def normal (F : ℂ → ℂ) (z : ℂ) := -deriv F z / (z^2 * F z)

theorem response (k : ℝ) {z : ℂ} (hz : z ≠ 0) (hp : 1 + (k:ℂ) * z ≠ 0) :
    normal (profile k) z = (k:ℂ)^2 / (z*(1+k*z)) := by
  rw [normal,(profile_rate k z).deriv,profile]
  have he := Complex.exp_ne_zero (-(k:ℂ)*z)
  field_simp

#print axioms extension_iff
#print axioms profile_rate
#print axioms response

end ADM.Quantum.HJ.RadialTT
