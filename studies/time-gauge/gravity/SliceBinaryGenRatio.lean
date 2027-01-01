import SliceBinaryGenSymbol

/-! # Comparing normal speeds and inverse induced metrics at a common jet -/
noncomputable section
namespace ADM.Slice.Sample.Binary
open Filter Set Pair
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000

variable {f g : Frame} {z : Jet}

/-- The spatial metric applied to one vector, regarded as a covector. -/
def lower (f : Frame) (z : Jet) (u : X) : Cov := (f.g z.1 (z.2 u)).comp z.2

theorem up_lower (hf : z ∈ f.dom) (u : X) : f.up z (lower f z u) = u := by
  by_contra hne
  have hp := f.pos z hf _ (sub_ne_zero.mpr hne)
  have he (v : X) : f.g z.1 (z.2 (f.up z (lower f z u) - u)) (z.2 v) = 0 := by
    rw [map_sub,map_sub,ContinuousLinearMap.sub_apply,f.raise z hf]
    exact sub_self _
  exact hp.ne' (he _)

/-- The ratio is the coefficient of the second normal modulo the common
tangent space. Swapping metrics inverts this coefficient. -/
theorem ratio_mul (hf : z ∈ f.dom) (hg : z ∈ g.dom) :
    ratio f g z * ratio g f z = 1 := by
  have he := congrArg (g.g z.1 (g.n z)) (f.split_formula hf (g.n z))
  rw [g.unit z hg,map_add,map_smul,g.orth z hg,add_zero,
    f.sym z hf (g.n z) _,smul_eq_mul] at he
  unfold ratio
  linarith only [he]

theorem response_smul (hf : z ∈ f.dom) (hg : z ∈ g.dom) (l : Cov) :
    ratio f g z • response f g z l =
      (ratio f g z - 1) • (g.up z l - ratio f g z • f.up z l) := by
  have hc : ratio f g z * (1 - ratio g f z) = ratio f g z - 1 := by
    rw [mul_sub,mul_one,ratio_mul hf hg]
  rw [response,smul_add,smul_smul,smul_smul,hc]
  module

/-- At a jet with unequal normal speed, invisibility in all spatial
directions forces the induced metrics to be proportional. -/
theorem proportional (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (hr : ratio f g z ≠ 1) (hz : ∀ l : Cov, response f g z l = 0) (u v : X) :
    f.g z.1 (z.2 u) (z.2 v) = ratio f g z * g.g z.1 (z.2 u) (z.2 v) := by
  have hl := response_smul hf hg (lower f z u)
  rw [hz,smul_zero,up_lower hf] at hl
  have he := sub_eq_zero.mp ((smul_eq_zero.mp hl.symm).resolve_left (sub_ne_zero.mpr hr))
  have ha := g.raise z hg (lower f z u) v
  rw [he,map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at ha
  exact ha.symm

/-- Two coefficients of a symmetric real secant recover the mixed term. -/
private theorem quadratic (a b : V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ) (x y u v : V)
    {t : ℝ} (ht : 0 < t)
    (h₀ : a x y = r * b x y)
    (hp : a (x + t • u) (y + t • v) = r * b (x + t • u) (y + t • v))
    (hm : a (x + (-t) • u) (y + (-t) • v) = r * b (x + (-t) • u) (y + (-t) • v)) :
    a u v = r * b u v := by
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul] at hp hm
  apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
  linear_combination (hp + hm)/2 - h₀

/-- Invisibility for every nearby slope forces equal normal speed.
No continuity of the ambient metrics is needed. -/
theorem ratio_one (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (hz : ∀ᶠ J' in 𝓝 z.2, ∀ l : Cov, response f g (z.1,J') l = 0) :
    ratio f g z = 1 := by
  by_contra hr
  let a := TorusSpace.axis 0
  let b := TorusSpace.axis 1
  let c := TorusSpace.axis 2
  let D : J := (ContinuousLinearMap.proj (0:Fin 3) : Cov).smulRight (f.n z) +
    (ContinuousLinearMap.proj (1:Fin 3) : Cov).smulRight (g.n z)
  have hDa : D a = f.n z := by norm_num [D,a,TorusSpace.axis]
  have hDb : D b = g.n z := by norm_num [D,b,TorusSpace.axis]
  have hDc : D c = 0 := by
    simp [D,c,TorusSpace.axis,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  have hc : c ≠ 0 := by
    intro he
    have := congrFun he 2
    norm_num [c,TorusSpace.axis] at this
  let Z := fun t : ℝ => (z.1,z.2 + t • D)
  have ht : Tendsto Z (𝓝 0) (𝓝 z) := by
    have he : Z 0 = z := by simp [Z]
    exact he ▸ (show Continuous Z by unfold Z; fun_prop).continuousAt (x:=0)
  have hs : Tendsto (fun t => ratio f g (Z t)) (𝓝 0) (𝓝 (ratio f g z)) := by
    have h₁ := (f.smoothAt hf).continuousAt.tendsto.comp ht
    have h₂ := (g.smoothAt hg).continuousAt.tendsto.comp ht
    have hp : Continuous (fun v : V × V => -f.g z.1 v.1 v.2) := by fun_prop
    exact hp.continuousAt.tendsto.comp (h₁.prodMk_nhds h₂)
  have hq := proportional hf hg hr hz.self_of_nhds
  have hx : ∀ᶠ t in 𝓝 (0:ℝ),
      f.g z.1 (z.2 a + t • f.n z) (z.2 b + t • g.n z) =
      ratio f g z * g.g z.1 (z.2 a + t • f.n z) (z.2 b + t • g.n z) := by
    filter_upwards [ht.eventually (f.isOpen.eventually_mem hf),
      ht.eventually (g.isOpen.eventually_mem hg),(continuous_snd.continuousAt.tendsto.comp ht).eventually hz,
      hs.eventually (eventually_ne_nhds hr)] with t h₁ h₂ h₃ h₄
    have he := proportional h₁ h₂ h₄ h₃
    have hzc : (Z t).2 c = z.2 c := by
      simp only [Z,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hDc,smul_zero,add_zero]
    have hec := he c c
    rw [hzc] at hec
    have hab : ratio f g (Z t) = ratio f g z :=
      mul_right_cancel₀ (g.pos z hg c hc).ne' (hec.symm.trans (hq c c))
    have hes := he a b
    rw [hab] at hes
    simpa only [Z,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hDa,hDb] using hes
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,htp,hp,hm⟩ := (hpos.and
    ((hx.and (hn.eventually hx)).filter_mono nhdsWithin_le_nhds)).exists
  have he := quadratic (f.g z.1) (g.g z.1) (ratio f g z) _ _ _ _ htp (hq a b) hp hm
  rw [g.sym z hg (f.n z) (g.n z)] at he
  have hm' := ratio_mul hf hg
  change ratio f g z * (-g.g z.1 (g.n z) (f.n z)) = 1 at hm'
  apply hr
  change -f.g z.1 (f.n z) (g.n z) = 1
  rw [he,← mul_neg,hm']

#print axioms ratio_mul
#print axioms response_smul
#print axioms proportional
#print axioms ratio_one
end ADM.Slice.Sample.Binary
