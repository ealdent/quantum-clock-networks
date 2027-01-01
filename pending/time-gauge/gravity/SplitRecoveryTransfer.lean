import SplitRecoverySharp

/-! # The hypotheses before and after removing the leading scale -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 700000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {x y : ℕ → H} {v : H}

variable {s : ℕ → ℝ} {B : Wave.Form β κ}

theorem symmetric_rescale (ha : Energy.Symmetric A) (s : ℕ → ℝ) :
    Energy.Symmetric (rescale s A) := by
  intro j u w
  rw [rescale,LinearMap.smul_apply,LinearMap.smul_apply,gram_smul_left,
    gram_smul_right,map_inv₀,Complex.conj_ofReal,ha j]

theorem centered_rescale (ha : Wave.Converges A B) (hs : Tendsto s atTop atTop) :
    Centered (rescale s A) := by
  have hi : Tendsto (fun j => (s j:ℂ)⁻¹) atTop (𝓝 0) := by
    have ht := (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero.comp hs)
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using ht
  intro u w
  simpa only [rescale,LinearMap.smul_apply,gram_smul_right,zero_mul] using hi.mul (ha u w)

/-- An unscaled regulator already converging as forms supplies the centered condition. -/
theorem Graph.obstruction (hg : Graph J A x y) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 v)) (hv : v ≠ 0)
    (z : ℕ → ℂ) :
    Tendsto (fun j => ‖y j - z j • x j‖) atTop atTop :=
  hg.shifted h hJ (centered_rescale ha hs) hs hx hv z

/-- Every bounded sequence of normalized outputs converges weakly to zero, including
those attaining the bound in norm. -/
theorem Graph.weak_zero (hg : Graph J A x y) (h : Moments A V) (hJ : Realizes J)
    (h₁ : Centered A) (hx : Tendsto x atTop (𝓝 v))
    (hy : ∃ C : ℝ, ∀ᶠ j in atTop, ‖y j‖ ≤ C) (w : H) :
    Tendsto (fun j => ⟪y j,w⟫_ℂ) atTop (𝓝 0) := by
  rw [←inner_zero_left (𝕜:=ℂ) w]
  refine moving hJ.dense hy ?_ (tendsto_const_nhds (x:=w))
  intro u
  have hm := (Complex.continuous_conj.tendsto _).comp (h.moving_first hJ h₁ hx u)
  rw [inner_zero_left,←map_zero (starRingEnd ℂ)]
  refine hm.congr' ?_
  filter_upwards with j
  rw [Function.comp_apply,←hg j]
  exact inner_conj_symm _ _

theorem Moments.sharp_weak (h : Moments A V) (hJ : Realizes J) (h₁ : Centered A)
    (v : H) :
    ∃ u : ℕ → Poly β κ,
      Tendsto (fun j => J (u j)) atTop (𝓝 v) ∧
      Tendsto (fun j => ‖J (A j (u j))‖) atTop (𝓝 (Real.sqrt V * ‖v‖)) ∧
      ∀ w : H, Tendsto (fun j => ⟪J (A j (u j)),w⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨u,hx,hy⟩ := h.sharp hJ v
  exact ⟨u,hx,hy,(hJ.polynomial_graph h.symmetric u).weak_zero h hJ h₁ hx
    hy.isBoundedUnder_le.eventually_le⟩

#print axioms symmetric_rescale
#print axioms centered_rescale
#print axioms Graph.obstruction
#print axioms Graph.weak_zero
#print axioms Moments.sharp_weak
end ADM.SplitWick.Recovery
