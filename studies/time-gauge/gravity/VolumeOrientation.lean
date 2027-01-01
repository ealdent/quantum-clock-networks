import VolumeJointLaw

/-! # Position measurements do not orient the momentum branch

The signed logarithm of V and the sign of the initial normal derivative
are different questions. For real initial packets the two normal
orientations give conjugate histories with identical position laws.
-/
noncomputable section
namespace ADM.Cone.Volume
open KG MeasureTheory Set
set_option maxHeartbeats 960000

def reflect (f : Field) : Field := fun p => star (f p)

theorem dt_reflect {f : Field} (hf : Differentiable ℝ f) :
    dt (reflect f) = reflect (dt f) := by
  funext p
  have h : Differentiable ℝ (fun t => f (t,p.2)) :=
    hf.comp (differentiable_id.prodMk (differentiable_const _))
  exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.1 (h p.1).hasDerivAt).deriv

theorem dx_reflect {f : Field} (hf : Differentiable ℝ f) :
    dx (reflect f) = reflect (dx f) := by
  funext p
  have h : Differentiable ℝ (fun x => f (p.1,x)) :=
    hf.comp ((differentiable_const _).prodMk differentiable_id)
  exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.2 (h p.2).hasDerivAt).deriv

variable {v κ q V : ℝ} {g : ℝ → ℂ}

theorem evolve_conj (hv : v ≠ 0) (κ q : ℝ) (hg : ContDiff ℝ 2 g)
    (hr : ∀ x, star (g x) = g x) :
    reflect (evolve v (U κ q) κ g) = evolve v (U (-κ) q) (-κ) g := by
  have hU : U (-κ) q = U κ q := by ext p; simp [U]
  rw [hU]
  have he := initialVelocity_c1 κ hg
  have hf : ContDiff ℝ 2 (evolve v (U κ q) κ g) := evolution_c2 v (U_c1 κ q) hg he
  refine evolution_unique hv (U_c1 κ q) hg (initialVelocity_c1 (-κ) hg)
    (Complex.conjCLE.contDiff.comp hf) ?_ ?_ ?_
  · intro p
    rw [dt_reflect (hf.differentiable (by decide)),dt_reflect ((dt_smooth hf).differentiable le_rfl),
      dx_reflect (hf.differentiable (by decide)), dx_reflect ((dx_smooth hf).differentiable le_rfl)]
    simp only [reflect,evolve,evolution_eq hv (U_c1 κ q) hg he,Complex.star_def,
      map_sub,map_mul,map_pow,Complex.conj_ofReal]
  · intro x
    rw [reflect,evolve,evolution_trace v (U_c1 κ q) hg he,hr]
  · intro x
    rw [dt_reflect (hf.differentiable (by decide)),reflect,evolve,
      evolution_velocity hv (U_c1 κ q) hg he]
    rw [initialVelocity,star_mul,hr,initialVelocity,Complex.star_def]
    simp only [map_sub,map_mul,map_div₀,map_one,map_ofNat,
      Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg]
    exact mul_comm _ _

theorem history_conj (hv : v ≠ 0) (κ q : ℝ) (hg : ContDiff ℝ 2 g)
    (hr : ∀ x, star (g x) = g x) :
    history v (-κ) q g = reflect (history v κ q g) := by
  funext p
  simp only [history,← evolve_conj hv κ q hg hr,pull,reflect,star_mul,Complex.star_def,
    Complex.conj_ofReal]
  exact mul_comm _ _

theorem branch_indistinguishable (hv : v ≠ 0) (κ q : ℝ) (hg : ContDiff ℝ 2 g)
    (hr : ∀ x, star (g x) = g x) (V : ℝ) :
    Read.position (slice (history v (-κ) q g) V) = Read.position (slice (history v κ q g) V) := by
  simp only [Read.position,history_conj hv κ q hg hr,mass,slice,reflect,norm_star]

theorem volume_without_orientation (hv : 0 < v) (hq : 0 ≤ q) (κ : ℝ)
    (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) (hne : g ≠ 0)
    (hpos : Sign.Positive g) :
    InjOn (fun V => tail (slice (history v κ q g) V)) (Ioi 0) ∧
      ∀ V, Read.position (slice (history v (-κ) q g) V) =
        Read.position (slice (history v κ q g) V) := by
  have hd := history_physical hv.ne' κ q hg
  refine ⟨tail_injective hv hq hg sg hne hpos hd (history_starts hv.ne' κ q hg),
    branch_indistinguishable hv.ne' κ q hg ?_⟩
  intro x
  rw [hpos x,Complex.star_def,Complex.conj_ofReal]

#print axioms dt_reflect
#print axioms dx_reflect
#print axioms evolve_conj
#print axioms history_conj
#print axioms branch_indistinguishable
#print axioms volume_without_orientation
end ADM.Cone.Volume
