import TorusTomographyRays

/-! # Normalized preparations and rank-one tests from an arbitrary dense complex subspace -/
noncomputable section
namespace ADM.Quantum.TorusTomography
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open TorusRead (read)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

structure Probe (D : Submodule ℂ E) where
  p : E
  x : E
  p_mem : p ∈ D
  x_mem : x ∈ D
  p_unit : ‖p‖ = 1
  x_unit : ‖x‖ = 1

variable {D : Submodule ℂ E}

omit [CompleteSpace E] in
private theorem unit_at {x : E} (h : ‖x‖ = 1) : Tendsto unit (𝓝 x) (𝓝 x) := by
  have hc : ContinuousAt unit x :=
    ((Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).inv₀
      (by simpa using h.trans_ne one_ne_zero)).smul continuousAt_id
  simpa only [unit,h,Complex.ofReal_one,inv_one,one_smul] using hc.tendsto

omit [CompleteSpace E] in
theorem dense_probe (hD : Dense (D : Set E)) {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (f : E × E → ℝ) (hc : Continuous f) (hn : f (p,x) ≠ 0) :
    ∃ w : Probe D, f (w.p,w.x) ≠ 0 := by
  have hp' : p ≠ 0 := norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hpu : Tendsto (fun z : E × E => unit z.1) (𝓝 (p,x)) (𝓝 p) :=
    (unit_at hp).comp continuous_fst.continuousAt
  have hxu : Tendsto (fun z : E × E => unit z.2) (𝓝 (p,x)) (𝓝 x) :=
    (unit_at hx).comp continuous_snd.continuousAt
  have he : ∀ᶠ z : E × E in 𝓝 (p,x), z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ f (unit z.1,unit z.2) ≠ 0 :=
    (continuous_fst.continuousAt.eventually_ne hp').and
      ((continuous_snd.continuousAt.eventually_ne hx').and
        (((hc.tendsto _).comp (hpu.prodMk_nhds hxu)).eventually_ne hn))
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp he
  obtain ⟨z,hz,hz'⟩ := (hD.prod hD).exists_mem_open ho ⟨_,hm⟩
  obtain ⟨h1,h2,h3⟩ := hU hz'
  exact ⟨⟨unit z.1,unit z.2,D.smul_mem _ hz.1,D.smul_mem _ hz.2,
    unit_norm h1,unit_norm h2⟩,h3⟩

variable (A : Path E) (κ s : ℝ) {I : Set ℝ}

theorem value_cont (t : ℝ) :
    Continuous (fun w : E × E => read A κ s w.1 w.2 t) :=
  (continuous_fst.inner (𝕜:=ℂ) ((A.U κ s t).continuous.comp continuous_snd)).norm.pow 2

theorem slope_cont (t : ℝ) :
    Continuous (fun w : E × E => deriv (read A κ s w.1 w.2) t) := by
  simp only [(TorusRead.read_derivative _ _ _ _ _ _).deriv]
  exact continuous_const.mul
    ((continuous_fst.inner (𝕜:=ℂ) ((A.U κ s t).continuous.comp continuous_snd)).inner
      (𝕜:=ℝ) (continuous_fst.inner (𝕜:=ℂ) ((deriv (A.U κ s) t).continuous.comp continuous_snd)))

theorem diagonal_probe (hD : Dense (D : Set E)) (hk : κ ≠ 0) (ha : Active A I)
    {r : ℝ} (hr : r ∈ I) :
    ∃ w : Probe D, deriv (read A κ s w.p w.x) r ≠ 0 := by
  obtain ⟨p,x,hp,hx,hn⟩ := on_diagonal A κ s hk ha hr
  exact dense_probe hD hp hx _ (slope_cont A κ s r) hn

theorem separated_probe (hD : Dense (D : Set E)) (hn : NoReturn A κ I)
    {r t : ℝ} (hr : r ∈ I) (ht : t ∈ I) (h : r ≠ t) :
    ∃ w : Probe D, read A κ s w.p w.x r ≠ read A κ s w.p w.x t := by
  obtain ⟨p,x,hp,hx,he⟩ := off_diagonal A κ s hn hr ht h
  obtain ⟨w,hw⟩ := dense_probe hD hp hx _ ((value_cont A κ s r).sub (value_cont A κ s t))
    (sub_ne_zero.mpr he)
  exact ⟨w,sub_ne_zero.mp hw⟩

#print axioms dense_probe
#print axioms diagonal_probe
#print axioms separated_probe

end ADM.Quantum.TorusTomography
