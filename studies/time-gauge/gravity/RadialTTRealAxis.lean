import RadialTTAnalytic

/-! # Both real components of an analytic Lorentzian mode solve the Euclidean problem -/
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

def part (u : ℂ →L[ℝ] ℝ) (F : ℂ → ℂ) (x : ℝ) := u (F x)

theorem part_rate (u : ℂ →L[ℝ] ℝ) (h : AnalyticOnNhd ℂ F univ) (x : ℝ) :
    HasDerivAt (part u F) (part u (deriv F) x) x :=
  u.hasFDerivAt.comp_hasDerivAt x
    (h (x:ℂ) (mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal

theorem euclidean (u : ℂ →L[ℝ] ℝ) (hc : c ≠ 0) (h : AnalyticOnNhd ℂ F univ)
    (e : Canonical c k F) : Solves k (part u F) := by
  have hd : deriv (part u F) = part u (deriv F) := funext fun x => (part_rate u h x).deriv
  refine ⟨fun r _ => (part_rate u h r).differentiableAt,?_,?_⟩
  · rw [hd]
    exact fun r _ => (part_rate u h.deriv r).differentiableAt
  intro r _
  rw [hd,(part_rate u h.deriv r).deriv,part,part,part]
  have eq := (canonical_global hc h).mp e r
  have E : r • deriv (deriv F) r = (2:ℝ) • deriv F r + (k^2*r) • F r := by
    simp only [Complex.real_smul,Complex.ofReal_ofNat,Complex.ofReal_mul,Complex.ofReal_pow]
    rw [radial] at eq
    linear_combination eq
  simpa only [map_smul,map_add,smul_eq_mul] using congrArg u E

def NoGrowth (k : ℝ) (F : ℂ → ℂ) :=
  Tendsto (fun r : ℝ => (Real.exp (-k*r)/r) • F r) atTop (𝓝 0)

theorem NoGrowth.real (w : NoGrowth k F) (u : ℂ →L[ℝ] ℝ) : Regular k (part u F) := by
  have a := (u.continuous.tendsto 0).comp w
  rw [map_zero] at a
  refine a.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,map_smul,smul_eq_mul,part]
  ring

theorem restrict_axis (u : ℂ →L[ℝ] ℝ) (hc : c ≠ 0) (h : AnalyticOnNhd ℂ F univ)
    (e : Canonical c k F) (w : NoGrowth k F) : Dirichlet k (u (F 0)) (part u F) := by
  refine ⟨euclidean u hc h e,w.real u,?_⟩
  have l := (part_rate u h 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa only [part,Complex.ofReal_zero] using l

#print axioms euclidean
#print axioms restrict_axis

end ADM.Quantum.HJ.RadialTT
