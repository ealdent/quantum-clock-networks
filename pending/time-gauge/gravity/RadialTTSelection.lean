import RadialTTRealAxis

/-! # Characterizing the selected entire Hamiltonian orbit without positing a Riccati datum -/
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

/-- A boundary-normalized solution of the Lorentzian Hamilton equations,
holomorphic in the rotated conformal coordinate and without a growing mode
on the positive Euclidean axis. -/
structure Selected (c k : ℝ) (F : ℂ → ℂ) : Prop where
  entire : AnalyticOnNhd ℂ F univ
  canonical : Canonical c k F
  boundary : F 0 = 1
  growth : NoGrowth k F

theorem Selected.extension (hc : c ≠ 0) (hk : 0 < k) (e : Selected c k F) :
    Extension k F := by
  refine ⟨e.entire,U k,unit_dirichlet hk,?_⟩
  intro r hr
  have v (u : ℂ →L[ℝ] ℝ) := unique hk
    (restrict_axis u hc e.entire e.canonical e.growth) r hr
  apply Complex.ext
  · simpa only [part,e.boundary,Complex.reCLM_apply,Complex.one_re,one_mul,
      Complex.ofReal_re] using v Complex.reCLM
  · simpa only [part,e.boundary,Complex.imCLM_apply,Complex.one_im,zero_mul,
      Complex.ofReal_im] using v Complex.imCLM

theorem selected_iff (hc : c ≠ 0) (hk : 0 < k) : Selected c k F ↔ F = profile k := by
  constructor
  · exact fun h => (extension_iff hk).mp (h.extension hc hk)
  rintro rfl
  refine ⟨analytic k,canonical_profile hc k,by simp [profile],?_⟩
  have e := (regular_of_limit hk (decays hk))
  unfold Regular at e
  have t := (Complex.continuous_ofReal.tendsto 0).comp e
  rw [Complex.ofReal_zero] at t
  refine t.congr' (Eventually.of_forall fun r => ?_)
  simp only [Function.comp_apply,Complex.real_smul,on_real,Complex.ofReal_mul,Complex.ofReal_div]
  ring

theorem Selected.wave (hc : c ≠ 0) (hk : 0 < k) (e : Selected c k F) (t : ℝ) :
    position c F t ≠ 0 ∧ momentum c F t / position c F t = width c k (datum c) t := by
  constructor
  · rw [position,(selected_iff hc hk).mp e,profile]
    exact mul_ne_zero (regular_point _ _ _) (Complex.exp_ne_zero _)
  · apply mul_left_cancel₀ Complex.I_ne_zero
    rw [← mul_div_assoc,phase_ratio hc]
    exact (clock hc hk (e.extension hc hk) t).1

theorem Selected.damped_iff (hc : c ≠ 0) (hk : 0 < k) (e : Selected c k F)
    (t : ℝ) (d : ℂ) :
    momentum c F t / position c F t = width c k d t ↔ d = datum c := by
  rw [← mul_right_inj' Complex.I_ne_zero,← mul_div_assoc,phase_ratio hc]
  exact selects_iff hc (size_pos c t) hk (e.extension hc hk) d

#print axioms selected_iff
#print axioms Selected.wave
#print axioms Selected.damped_iff

end ADM.Quantum.HJ.RadialTT
