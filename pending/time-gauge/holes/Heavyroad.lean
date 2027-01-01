import Everyinside

/- **In every state without time each wave carries the content along its own story, also if the matter changes the black hole.**

In `Everyinside` the matter inside of the black hole is light, and the sizes of space follow the path of the empty black hole. Here the matter may be heavy. Its energy has a mean part `κ e` that depends on the sizes of space, and a rest `h` that acts on the states of the content. The equation without time is `∂_s ∂_c Ψ = - κ (κ - κ e - h) Ψ`.

**The path with matter.** Let `κ σ` be the phase of the sizes of space. The theory of relativity, in the form of Hamilton and Jacobi, asks for `σ_s σ_c = 1 - e`. Each solution `σ` describes a family of black holes that the matter has changed. Along their paths the content follows Schrödinger's equation with the rest `h` of the energy (`Ride`).

**The theorem** (`kept`, `stays`). Take any solution `Ψ` of the equation without time on a rectangle of sizes. Nothing is asked of its values on the edges. The part of it that lies along the wave and the story of the content (`seen`) is the same at every size `s` of the sphere, up to `C B / κ`. `B` is the largest length of `Ψ`, and `C` does not depend on `κ` or `Ψ`. The mean energy may be as large as `κ` itself. Only the rest `h` has to stay the same while `κ` grows.

**The proof.** The phase times the story solves the equation without time up to one term that does not grow with `κ` (`waveS_c`). Two solutions of the same equation exchange nothing (`exchange`).

What this does not show. `σ` and the story are given here and belong to the question. What else the state contains can change. `Mixedholes` takes the stories from the state. `Dustroad` has them for a black hole that is filled with matter at rest. The story must stay away from the two edges. What the equation itself leaves out is listed in `Anyinside`. -/
namespace Heavyroad
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **A story of the content in a black hole that the matter itself has changed.** On the rectangle of sizes `0 ≤ s ≤ T`, `c₀ ≤ c ≤ c₁` the mean energy of the matter is the part `e s c` of `κ`. `κ σ` is the phase of the sizes of space, and `σs`, `σc`, `σsc` are its slopes. The line `road` is the equation of relativity for the sizes with this mean energy (Hamilton and Jacobi). `χ` is the state of the content with the rest `h` of its energy, and the line `law` is Schrödinger's equation along the paths that belong to `σ`, together with the spreading of these paths. -/
structure Ride (e : ℝ → ℝ → ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (T c₀ c₁ : ℝ) (σ σs σc σsc : ℝ → ℝ → ℝ) (χ χs χc χsc : ℝ → ℝ → W) : Prop where
  c_σ : ContinuousOn (fun p : ℝ × ℝ => σ p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  c_σs : ContinuousOn (fun p : ℝ × ℝ => σs p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  c_σc : ContinuousOn (fun p : ℝ × ℝ => σc p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  c_σsc : ContinuousOn (fun p : ℝ × ℝ => σsc p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  c_χ : ContinuousOn (fun p : ℝ × ℝ => χ p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  c_χs : ContinuousOn (fun p : ℝ × ℝ => χs p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  c_χc : ContinuousOn (fun p : ℝ × ℝ => χc p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  c_χsc : ContinuousOn (fun p : ℝ × ℝ => χsc p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)
  σ_s : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun s => σ s c) (σs s c) s
  σ_c : ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (σ s) (σc s c) c
  σ_sc : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (σs s) (σsc s c) c
  χ_s : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun s => χ s c) (χs s c) s
  χ_c : ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (χ s) (χc s c) c
  χ_sc : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (χs s) (χsc s c) c
  road : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, σs s c * σc s c = 1 - e s c
  law : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, σc s c • χs s c + σs s c • χc s c + σsc s c • χ s c = -(Complex.I • h s c (χ s c))

omit [CompleteSpace W] in
/-- The amplitude between two rows. -/
theorem row {f g : ℝ → ℝ → W} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) (s : ℝ) : Continuous fun c => ⟪f s c, g s c⟫_ℂ := by
  have := (hf.inner (𝕜 := ℂ) hg).comp (Continuous.prodMk_right s)
  exact this

/-- **Two waves exchange nothing.** `Ψ` solves the equation without time with the energy `h`. `U` solves it up to the term `D` and is zero at the two edges. Then the amplitude between `U` and the slope of `Ψ` changes only by what `D` gives. -/
theorem exchange {κ T c₀ c₁ : ℝ} (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) (self : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, adjoint (h s c) = h s c)
    {U V D Ψ G : ℝ → ℝ → W} (so : Timeless κ h T c₀ c₁ Ψ G) (tc : Continuous fun p : ℝ × ℝ => U p.1 p.2) (tc' : Continuous fun p : ℝ × ℝ => V p.1 p.2) (Dc : Continuous fun p : ℝ × ℝ => D p.1 p.2)
    (d1 : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun s => U s c) (V s c) s)
    (d2 : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (V s) (-((κ : ℂ) • ((κ : ℂ) • U s c - h s c (U s c))) + D s c) c)
    (e₀ : ∀ s ∈ Icc 0 T, V s c₀ = 0) (e₁ : ∀ s ∈ Icc 0 T, V s c₁ = 0) :
    ‖(∫ c in c₀..c₁, ⟪U T c, G T c⟫_ℂ) - ∫ c in c₀..c₁, ⟪U 0 c, G 0 c⟫_ℂ‖ ≤ ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖D s c‖ * ‖Ψ s c‖ := by
  have hΨ : Continuous fun p : ℝ × ℝ => h p.1 p.2 (Ψ p.1 p.2) := hc.clm_apply so.whole
  have vc : Continuous fun p : ℝ × ℝ => -((κ : ℂ) • ((κ : ℂ) • Ψ p.1 p.2 - h p.1 p.2 (Ψ p.1 p.2))) := (((so.whole.const_smul (κ : ℂ)).sub hΨ).const_smul (κ : ℂ)).neg
  have hU : Continuous fun p : ℝ × ℝ => h p.1 p.2 (U p.1 p.2) := hc.clm_apply tc
  have rc : Continuous fun p : ℝ × ℝ => -((κ : ℂ) • ((κ : ℂ) • U p.1 p.2 - h p.1 p.2 (U p.1 p.2))) + D p.1 p.2 := (((tc.const_smul (κ : ℂ)).sub hU).const_smul (κ : ℂ)).neg.add Dc
  refine small (intervalIntegral.integral_nonneg T0 fun s _ => intervalIntegral.integral_nonneg c01 fun c _ => by positivity) fun z hz => ?_
  have key := outflow (T := T) (c₀ := c₀) (c₁ := c₁) (A := fun s c => (z * ⟪U s c, G s c⟫_ℂ).re)
    (A' := fun s c => (z * (⟪U s c, -((κ : ℂ) • ((κ : ℂ) • Ψ s c - h s c (Ψ s c)))⟫_ℂ + ⟪V s c, G s c⟫_ℂ)).re)
    (B := fun s c => (z * -⟪V s c, Ψ s c⟫_ℂ).re)
    (B' := fun s c => (z * -(⟪V s c, G s c⟫_ℂ + ⟪-((κ : ℂ) • ((κ : ℂ) • U s c - h s c (U s c))) + D s c, Ψ s c⟫_ℂ)).re)
    (R := fun s c => ‖D s c‖ * ‖Ψ s c‖) T0 c01
    (Complex.continuous_re.comp (continuous_const.mul (tc.inner so.whole')))
    (Complex.continuous_re.comp (continuous_const.mul ((tc.inner vc).add (tc'.inner so.whole'))))
    (Complex.continuous_re.comp (continuous_const.mul (tc'.inner so.whole).neg))
    (Complex.continuous_re.comp (continuous_const.mul ((tc'.inner so.whole').add (rc.inner so.whole)).neg))
    (Dc.norm.mul so.whole.norm)
    (fun s hs c hc => turned_slope (f' := fun s => ⟪U s c, -((κ : ℂ) • ((κ : ℂ) • Ψ s c - h s c (Ψ s c)))⟫_ℂ + ⟪V s c, G s c⟫_ℂ) z ((d1 s hs c hc).inner ℂ (so.inward s hs c hc)))
    (fun s hs c hc => turned_slope (f' := fun c => -(⟪V s c, G s c⟫_ℂ + ⟪-((κ : ℂ) • ((κ : ℂ) • U s c - h s c (U s c))) + D s c, Ψ s c⟫_ℂ)) z ((d2 s hs c hc).inner ℂ (so.along s (Ioo_subset_Icc_self hs) c hc)).neg)
    (fun s hs c hc => by
      have sw : ⟪h s c (U s c), Ψ s c⟫_ℂ = ⟪U s c, h s c (Ψ s c)⟫_ℂ := by rw [← adjoint_inner_right, self s hs c hc]
      have e : ⟪U s c, -((κ : ℂ) • ((κ : ℂ) • Ψ s c - h s c (Ψ s c)))⟫_ℂ + ⟪V s c, G s c⟫_ℂ + -(⟪V s c, G s c⟫_ℂ + ⟪-((κ : ℂ) • ((κ : ℂ) • U s c - h s c (U s c))) + D s c, Ψ s c⟫_ℂ) = -⟪D s c, Ψ s c⟫_ℂ := by
        rw [inner_add_left, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, sw, Complex.conj_ofReal]
        ring
      show (z * _).re + (z * _).re ≤ _
      rw [← Complex.add_re, ← mul_add, e]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hz, one_mul, norm_neg]
      exact norm_inner_le_norm _ _)
  have b : ∀ s ∈ Icc 0 T, (z * -⟪V s c₁, Ψ s c₁⟫_ℂ).re - (z * -⟪V s c₀, Ψ s c₀⟫_ℂ).re = 0 := fun s hs => by
    rw [e₁ s hs, e₀ s hs, inner_zero_left, inner_zero_left]
    simp
  have b0 : ∫ s in (0 : ℝ)..T, ((z * -⟪V s c₁, Ψ s c₁⟫_ℂ).re - (z * -⟪V s c₀, Ψ s c₀⟫_ℂ).re) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => b s (by rwa [uIcc_of_le T0] at hs), intervalIntegral.integral_zero]
  rw [b0, add_zero] at key
  refine le_trans (le_of_eq ?_) key
  have re : ∀ s, (z * ∫ c in c₀..c₁, ⟪U s c, G s c⟫_ℂ).re = ∫ c in c₀..c₁, (z * ⟪U s c, G s c⟫_ℂ).re := fun s => by
    rw [← intervalIntegral.integral_const_mul]
    exact (Complex.reCLM.intervalIntegral_comp_comm ((continuous_const.mul (row tc so.whole' s)).intervalIntegrable _ _)).symm
  have rr : ∀ s, IntervalIntegrable (fun c => (z * ⟪U s c, G s c⟫_ℂ).re) volume c₀ c₁ := fun s => by
    have := Complex.continuous_re.comp (continuous_const.mul (row tc so.whole' s) : Continuous fun c => z * ⟪U s c, G s c⟫_ℂ)
    exact Continuous.intervalIntegrable this _ _
  rw [mul_sub, Complex.sub_re, re, re, ← intervalIntegral.integral_sub (rr T) (rr 0)]

/-- The wave of a story: the phase of the sizes of space times the state of the content. -/
noncomputable def wave (κ : ℝ) (σ : ℝ → ℝ → ℝ) (χ : ℝ → ℝ → W) (s c : ℝ) : W := turn (κ * σ s c) • χ s c

/-- Its slope in `s`. -/
noncomputable def waveS (κ : ℝ) (σ σs : ℝ → ℝ → ℝ) (χ χs : ℝ → ℝ → W) (s c : ℝ) : W := turn (κ * σ s c) • ((Complex.I * (κ * σs s c : ℝ)) • χ s c + χs s c)

/-- The whole energy of the matter: the mean energy `κ e` and the rest `h`. -/
noncomputable def total (κ : ℝ) (e : ℝ → ℝ → ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (s c : ℝ) : W →L[ℂ] W := (κ * e s c : ℝ) • ContinuousLinearMap.id ℂ W + h s c

theorem spin {κ : ℝ} {f : ℝ → ℝ} {f' x : ℝ} (d : HasDerivAt f f' x) : HasDerivAt (fun x => turn (κ * f x)) (Complex.I * (κ * f' : ℝ) * turn (κ * f x)) x := by
  have := HasDerivAt.scomp (g₁ := fun x : ℝ => turn (κ * x)) x (Anyroom.turn_moves κ (f x)) d
  refine this.congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring

section slopes
variable {e : ℝ → ℝ → ℝ} {h : ℝ → ℝ → W →L[ℂ] W} {κ T c₀ c₁ : ℝ} {σ σs σc σsc : ℝ → ℝ → ℝ} {χ χs χc χsc : ℝ → ℝ → W}

omit [CompleteSpace W] in
theorem wave_s (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) {s c : ℝ} (hs : s ∈ Ioo 0 T) (hc : c ∈ Ioo c₀ c₁) : HasDerivAt (fun s => wave κ σ χ s c) (waveS κ σ σs χ χs s c) s := by
  refine ((spin (o.σ_s s hs c hc)).smul (o.χ_s s hs c hc)).congr_deriv ?_
  unfold waveS
  module

omit [CompleteSpace W] in
theorem wave_c (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) {s c : ℝ} (hs : s ∈ Icc 0 T) (hc : c ∈ Ioo c₀ c₁) :
    HasDerivAt (wave κ σ χ s) (turn (κ * σ s c) • χc s c + (Complex.I * (κ * σc s c : ℝ)) • wave κ σ χ s c) c := by
  refine ((spin (o.σ_c s hs c hc)).smul (o.χ_c s hs c hc)).congr_deriv ?_
  rw [wave, smul_smul]

omit [CompleteSpace W] in
/-- **The wave of a story solves the equation without time**, with the whole energy of the matter, up to the mixed slope of the story. -/
theorem waveS_c (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) {s c : ℝ} (hs : s ∈ Ioo 0 T) (hc : c ∈ Ioo c₀ c₁) :
    HasDerivAt (waveS κ σ σs χ χs s) (-((κ : ℂ) • ((κ : ℂ) • wave κ σ χ s c - total κ e h s c (wave κ σ χ s c))) + turn (κ * σ s c) • χsc s c) c := by
  have is := Ioo_subset_Icc_self hs
  have d : HasDerivAt (fun c => (Complex.I * ((κ * σs s c : ℝ) : ℂ))) (Complex.I * ((κ * σsc s c : ℝ) : ℂ)) c := (((o.σ_sc s hs c hc).const_mul κ).ofReal_comp).const_mul Complex.I
  refine ((spin (o.σ_c s is c hc)).smul ((d.smul (o.χ_c s is c hc)).add (o.χ_sc s hs c hc))).congr_deriv ?_
  have l : (Complex.I * (κ : ℂ)) • ((σc s c : ℂ) • χs s c + (σs s c : ℂ) • χc s c + (σsc s c : ℂ) • χ s c) = (κ : ℂ) • h s c (χ s c) := by
    have := o.law s hs c hc
    simp only [← Complex.coe_smul] at this
    rw [this, smul_neg, smul_smul, ← neg_smul]
    congr 1
    linear_combination -(κ : ℂ) * Complex.I_mul_I
  have r : (σs s c : ℂ) * (σc s c : ℂ) = 1 - (e s c : ℂ) := by exact_mod_cast o.road s hs c hc
  have t : total κ e h s c (wave κ σ χ s c) = turn (κ * σ s c) • (((κ : ℂ) * (e s c : ℂ)) • χ s c + h s c (χ s c)) := by
    show (κ * e s c : ℝ) • wave κ σ χ s c + h s c (wave κ σ χ s c) = _
    rw [← Complex.coe_smul, wave, map_smul]
    push_cast
    module
  have q : (κ : ℂ) * κ * ((σs s c : ℂ) * (σc s c : ℂ)) = (κ : ℂ) * κ * (1 - (e s c : ℂ)) := by rw [r]
  rw [t]
  have l2 := congrArg (fun x => turn (κ * σ s c) • x) l
  have q2 := congrArg (fun z : ℂ => (turn (κ * σ s c) * z) • χ s c) q
  simp only at l2 q2
  push_cast
  rw [wave]
  have i2 : (Complex.I * (κ * σc s c : ℂ) * turn (κ * σ s c)) • (Complex.I * (κ * σs s c : ℂ)) • χ s c = -((turn (κ * σ s c) * ((κ : ℂ) * κ * ((σs s c : ℂ) * (σc s c : ℂ)))) • χ s c) := by
    rw [smul_smul, ← neg_smul]
    congr 1
    linear_combination (κ : ℂ) ^ 2 * (σs s c : ℂ) * (σc s c : ℂ) * turn (κ * σ s c) * Complex.I_mul_I
  have u : ((fun c => Complex.I * ((κ : ℂ) * (σs s c : ℂ))) • χ s + χs s) c = (Complex.I * ((κ : ℂ) * (σs s c : ℂ))) • χ s c + χs s c := rfl
  rw [u, smul_add (Complex.I * (κ * σc s c : ℂ) * turn (κ * σ s c)), i2, q2]
  have l3 : turn (κ * σ s c) • (κ : ℂ) • h s c (χ s c) = (Complex.I * (κ : ℂ) * turn (κ * σ s c)) • ((σc s c : ℂ) • χs s c + (σs s c : ℂ) • χc s c + (σsc s c : ℂ) • χ s c) := by
    rw [← l2]
    module
  have g : -((κ : ℂ) • ((κ : ℂ) • turn (κ * σ s c) • χ s c - turn (κ * σ s c) • (((κ : ℂ) * (e s c : ℂ)) • χ s c + h s c (χ s c)))) =
      -((turn (κ * σ s c) * ((κ : ℂ) * κ * (1 - (e s c : ℂ)))) • χ s c) + turn (κ * σ s c) • (κ : ℂ) • h s c (χ s c) := by module
  rw [g, l3]
  module

end slopes

/-- **The amplitude to find a story at the size `s` of the sphere.** It is asked whether the sizes of space are in the wave and the content is in the state of the story. The factor `σc` is the flow of the wave through this size. With it the weight of the story is the same at all sizes. -/
noncomputable def seen (κ c₀ c₁ : ℝ) (σ σc : ℝ → ℝ → ℝ) (χ Ψ : ℝ → ℝ → W) (s : ℝ) : ℂ := ∫ c in c₀..c₁, (σc s c : ℂ) * ⟪wave κ σ χ s c, Ψ s c⟫_ℂ

section whole
variable {e : ℝ → ℝ → ℝ} {h : ℝ → ℝ → W →L[ℂ] W} {κ T c₀ c₁ : ℝ} {σ σs σc σsc : ℝ → ℝ → ℝ} {χ χs χc χsc Ψ G : ℝ → ℝ → W}

omit [CompleteSpace W] in
/-- The amplitude with the slope of the state and the one with the state itself differ by the factor `i κ` and by a term that does not grow with `κ`. -/
theorem parts (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) {h' : ℝ → ℝ → W →L[ℂ] W} (so : Timeless κ h' T c₀ c₁ Ψ G) (c01 : c₀ ≤ c₁) (a : Continuous fun p : ℝ × ℝ => σ p.1 p.2) (a' : Continuous fun p : ℝ × ℝ => σc p.1 p.2)
    (b : Continuous fun p : ℝ × ℝ => χ p.1 p.2) (b' : Continuous fun p : ℝ × ℝ => χc p.1 p.2) {s : ℝ} (hs : s ∈ Icc 0 T) (e₀ : χ s c₀ = 0) (e₁ : χ s c₁ = 0) :
    ‖(Complex.I * κ) * seen κ c₀ c₁ σ σc χ Ψ s - ∫ c in c₀..c₁, ⟪wave κ σ χ s c, G s c⟫_ℂ‖ ≤ ∫ c in c₀..c₁, ‖χc s c‖ * ‖Ψ s c‖ := by
  have tu : Continuous fun p : ℝ × ℝ => turn (κ * σ p.1 p.2) := (Lawstands.turn_cont κ).comp a
  have wc : Continuous fun p : ℝ × ℝ => wave κ σ χ p.1 p.2 := tu.smul b
  have zc : Continuous fun p : ℝ × ℝ => turn (κ * σ p.1 p.2) • χc p.1 p.2 := tu.smul b'
  have r1 := row wc so.whole s
  have r2 := row wc so.whole' s
  have r3 : Continuous fun c => ⟪turn (κ * σ s c) • χc s c, Ψ s c⟫_ℂ := by
    have := row (f := fun s c => turn (κ * σ s c) • χc s c) zc so.whole s
    exact this
  have f : Continuous fun c => (σc s c : ℂ) := by
    have := Complex.continuous_ofReal.comp (a'.comp (Continuous.prodMk_right s))
    exact this
  have r4 : Continuous fun c => (Complex.I * κ) * ((σc s c : ℂ) * ⟪wave κ σ χ s c, Ψ s c⟫_ℂ) := continuous_const.mul (f.mul r1)
  have d : ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun c => ⟪wave κ σ χ s c, Ψ s c⟫_ℂ) (⟪wave κ σ χ s c, G s c⟫_ℂ + (⟪turn (κ * σ s c) • χc s c, Ψ s c⟫_ℂ - (Complex.I * κ) * ((σc s c : ℂ) * ⟪wave κ σ χ s c, Ψ s c⟫_ℂ))) c := fun c hc => by
    refine ((wave_c (κ := κ) o hs hc).inner ℂ (so.along s hs c hc)).congr_deriv ?_
    rw [inner_add_left, inner_smul_left (wave κ σ χ s c), map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le c01 r1.continuousOn d ((r2.add (r3.sub r4)).intervalIntegrable _ _)
  have z : ∀ c, χ s c = 0 → wave κ σ χ s c = 0 := fun c e => by rw [wave, e, smul_zero]
  rw [z _ e₁, z _ e₀, inner_zero_left, inner_zero_left, sub_zero, intervalIntegral.integral_add (r2.intervalIntegrable _ _) ((r3.sub r4).intervalIntegrable _ _),
    intervalIntegral.integral_sub (r3.intervalIntegrable _ _) (r4.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at i
  have j : (Complex.I * κ) * seen κ c₀ c₁ σ σc χ Ψ s - ∫ c in c₀..c₁, ⟪wave κ σ χ s c, G s c⟫_ℂ = ∫ c in c₀..c₁, ⟪turn (κ * σ s c) • χc s c, Ψ s c⟫_ℂ := by
    rw [seen]
    linear_combination -i
  have n : Continuous fun c => ‖χc s c‖ * ‖Ψ s c‖ := by
    have := (b'.norm.mul so.whole.norm).comp (Continuous.prodMk_right s)
    exact this
  rw [j]
  refine (intervalIntegral.norm_integral_le_integral_norm c01).trans (intervalIntegral.integral_mono_on c01 (r3.norm.intervalIntegrable _ _) (n.intervalIntegrable _ _) fun c _ => ?_)
  refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [norm_smul, turn_norm, one_mul]

/-- The theorem for stories whose parts are continuous on the whole plane. -/
theorem kept_plain (κ0 : 0 < κ) (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) (so : Timeless κ (total κ e h) T c₀ c₁ Ψ G)
    (ec : Continuous fun p : ℝ × ℝ => e p.1 p.2) (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) (self : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, adjoint (h s c) = h s c)
    (a : Continuous fun p : ℝ × ℝ => σ p.1 p.2) (a₁ : Continuous fun p : ℝ × ℝ => σs p.1 p.2) (a₂ : Continuous fun p : ℝ × ℝ => σc p.1 p.2)
    (b : Continuous fun p : ℝ × ℝ => χ p.1 p.2) (b₁ : Continuous fun p : ℝ × ℝ => χs p.1 p.2) (b₂ : Continuous fun p : ℝ × ℝ => χc p.1 p.2) (b₃ : Continuous fun p : ℝ × ℝ => χsc p.1 p.2)
    (e₀ : ∀ s ∈ Icc 0 T, χ s c₀ = 0 ∧ χs s c₀ = 0) (e₁ : ∀ s ∈ Icc 0 T, χ s c₁ = 0 ∧ χs s c₁ = 0) :
    ‖seen κ c₀ c₁ σ σc χ Ψ T - seen κ c₀ c₁ σ σc χ Ψ 0‖ ≤
      1 / κ * ((∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖χsc s c‖ * ‖Ψ s c‖) + (∫ c in c₀..c₁, ‖χc T c‖ * ‖Ψ T c‖) + ∫ c in c₀..c₁, ‖χc 0 c‖ * ‖Ψ 0 c‖) := by
  have tu : Continuous fun p : ℝ × ℝ => turn (κ * σ p.1 p.2) := (Lawstands.turn_cont κ).comp a
  have wc : Continuous fun p : ℝ × ℝ => wave κ σ χ p.1 p.2 := tu.smul b
  have f : Continuous fun p : ℝ × ℝ => Complex.I * ((κ * σs p.1 p.2 : ℝ) : ℂ) := continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul a₁))
  have vc : Continuous fun p : ℝ × ℝ => waveS κ σ σs χ χs p.1 p.2 := tu.smul ((f.smul b).add b₁)
  have Dc : Continuous fun p : ℝ × ℝ => turn (κ * σ p.1 p.2) • χsc p.1 p.2 := tu.smul b₃
  have tc : Continuous fun p : ℝ × ℝ => total κ e h p.1 p.2 := ((continuous_const.mul ec).smul continuous_const).add hc
  have ts : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, adjoint (total κ e h s c) = total κ e h s c := fun s hs c hc => by
    have i : adjoint (ContinuousLinearMap.id ℂ W) = ContinuousLinearMap.id ℂ W := by
      refine ((eq_adjoint_iff _ _).mpr fun x y => rfl).symm
    rw [total, map_add, self s hs c hc, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, i]
  have z : ∀ s c, χ s c = 0 ∧ χs s c = 0 → waveS κ σ σs χ χs s c = 0 := fun s c e => by rw [waveS, e.1, e.2, smul_zero, add_zero, smul_zero]
  have k := exchange (D := fun s c => turn (κ * σ s c) • χsc s c) T0 c01 tc ts so wc vc Dc (fun s hs c hc => wave_s o hs hc) (fun s hs c hc => waveS_c o hs hc) (fun s hs => z _ _ (e₀ s hs)) fun s hs => z _ _ (e₁ s hs)
  have p := fun s (hs : s ∈ Icc 0 T) => parts o so c01 a a₂ b b₂ hs (e₀ s hs).1 (e₁ s hs).1
  simp only [norm_smul, turn_norm, one_mul] at k
  have pT := p T (right_mem_Icc.mpr T0)
  have p0 := p 0 (left_mem_Icc.mpr T0)
  have n : ‖(Complex.I * κ) * (seen κ c₀ c₁ σ σc χ Ψ T - seen κ c₀ c₁ σ σc χ Ψ 0)‖ = κ * ‖seen κ c₀ c₁ σ σc χ Ψ T - seen κ c₀ c₁ σ σc χ Ψ 0‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg κ0.le]
  have sum : (Complex.I * κ) * (seen κ c₀ c₁ σ σc χ Ψ T - seen κ c₀ c₁ σ σc χ Ψ 0) =
      ((∫ c in c₀..c₁, ⟪wave κ σ χ T c, G T c⟫_ℂ) - ∫ c in c₀..c₁, ⟪wave κ σ χ 0 c, G 0 c⟫_ℂ) + ((Complex.I * κ) * seen κ c₀ c₁ σ σc χ Ψ T - ∫ c in c₀..c₁, ⟪wave κ σ χ T c, G T c⟫_ℂ)
        - ((Complex.I * κ) * seen κ c₀ c₁ σ σc χ Ψ 0 - ∫ c in c₀..c₁, ⟪wave κ σ χ 0 c, G 0 c⟫_ℂ) := by ring
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ κ0, mul_comm, ← n, sum]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k pT)) p0)

end whole

section hold
variable {α : Type*}

/-- A function on the rectangle, continued outside by its values on the edge. -/
noncomputable def hold (T c₀ c₁ : ℝ) (f : ℝ → ℝ → α) (s c : ℝ) : α := f (max 0 (min T s)) (max c₀ (min c₁ c))

variable {T c₀ c₁ : ℝ}

theorem hold_eq {f : ℝ → ℝ → α} {s c : ℝ} (hs : s ∈ Icc 0 T) (hc : c ∈ Icc c₀ c₁) : hold T c₀ c₁ f s c = f s c := by
  rw [hold, min_eq_right hs.2, max_eq_right hs.1, min_eq_right hc.2, max_eq_right hc.1]

theorem hold_cont [TopologicalSpace α] (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) {f : ℝ → ℝ → α} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)) : Continuous fun p : ℝ × ℝ => hold T c₀ c₁ f p.1 p.2 := by
  have m : Continuous fun p : ℝ × ℝ => (max 0 (min T p.1), max c₀ (min c₁ p.2)) := by fun_prop
  exact hf.comp_continuous m fun p => ⟨⟨le_max_left _ _, max_le T0 (min_le_left _ _)⟩, le_max_left _ _, max_le c01 (min_le_left _ _)⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hold_s {f : ℝ → ℝ → V} {v : V} {s c : ℝ} (hs : s ∈ Ioo 0 T) (hc : c ∈ Ioo c₀ c₁) (d : HasDerivAt (fun s => f s c) v s) : HasDerivAt (fun s => hold T c₀ c₁ f s c) v s :=
  d.congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) fun _ h => hold_eq (Ioo_subset_Icc_self h) (Ioo_subset_Icc_self hc))

theorem hold_c {f : ℝ → ℝ → V} {v : V} {s c : ℝ} (hs : s ∈ Icc 0 T) (hc : c ∈ Ioo c₀ c₁) (d : HasDerivAt (f s) v c) : HasDerivAt (hold T c₀ c₁ f s) v c :=
  d.congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds hc.1 hc.2) fun _ h => hold_eq hs (Ioo_subset_Icc_self h))

end hold

section rectangle
variable {e : ℝ → ℝ → ℝ} {h : ℝ → ℝ → W →L[ℂ] W} {κ T c₀ c₁ : ℝ} {σ σs σc σsc : ℝ → ℝ → ℝ} {χ χs χc χsc Ψ G : ℝ → ℝ → W}

omit [CompleteSpace W] in
theorem Ride.held (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) :
    Ride (hold T c₀ c₁ e) (hold T c₀ c₁ h) T c₀ c₁ (hold T c₀ c₁ σ) (hold T c₀ c₁ σs) (hold T c₀ c₁ σc) (hold T c₀ c₁ σsc) (hold T c₀ c₁ χ) (hold T c₀ c₁ χs) (hold T c₀ c₁ χc) (hold T c₀ c₁ χsc) where
  c_σ := (hold_cont T0 c01 o.c_σ).continuousOn
  c_σs := (hold_cont T0 c01 o.c_σs).continuousOn
  c_σc := (hold_cont T0 c01 o.c_σc).continuousOn
  c_σsc := (hold_cont T0 c01 o.c_σsc).continuousOn
  c_χ := (hold_cont T0 c01 o.c_χ).continuousOn
  c_χs := (hold_cont T0 c01 o.c_χs).continuousOn
  c_χc := (hold_cont T0 c01 o.c_χc).continuousOn
  c_χsc := (hold_cont T0 c01 o.c_χsc).continuousOn
  σ_s := fun s hs c hc => by
    rw [hold_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hc)]
    exact hold_s hs hc (o.σ_s s hs c hc)
  σ_c := fun s hs c hc => by
    rw [hold_eq hs (Ioo_subset_Icc_self hc)]
    exact hold_c hs hc (o.σ_c s hs c hc)
  σ_sc := fun s hs c hc => by
    rw [hold_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hc)]
    exact hold_c (Ioo_subset_Icc_self hs) hc (o.σ_sc s hs c hc)
  χ_s := fun s hs c hc => by
    rw [hold_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hc)]
    exact hold_s hs hc (o.χ_s s hs c hc)
  χ_c := fun s hs c hc => by
    rw [hold_eq hs (Ioo_subset_Icc_self hc)]
    exact hold_c hs hc (o.χ_c s hs c hc)
  χ_sc := fun s hs c hc => by
    rw [hold_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hc)]
    exact hold_c (Ioo_subset_Icc_self hs) hc (o.χ_sc s hs c hc)
  road := fun s hs c hc => by
    simp only [hold_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hc)]
    exact o.road s hs c hc
  law := fun s hs c hc => by
    simp only [hold_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hc)]
    exact o.law s hs c hc

omit [CompleteSpace W] in
theorem Ride.short (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) {t : ℝ} (ht : t ≤ T) : Ride e h t c₀ c₁ σ σs σc σsc χ χs χc χsc := by
  have i : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht
  have i' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht
  have j : Icc 0 t ×ˢ Icc c₀ c₁ ⊆ Icc 0 T ×ˢ Icc c₀ c₁ := prod_mono i Subset.rfl
  exact ⟨o.c_σ.mono j, o.c_σs.mono j, o.c_σc.mono j, o.c_σsc.mono j, o.c_χ.mono j, o.c_χs.mono j, o.c_χc.mono j, o.c_χsc.mono j, fun s hs => o.σ_s s (i' hs), fun s hs => o.σ_c s (i hs), fun s hs => o.σ_sc s (i' hs),
    fun s hs => o.χ_s s (i' hs), fun s hs => o.χ_c s (i hs), fun s hs => o.χ_sc s (i' hs), fun s hs => o.road s (i' hs), fun s hs => o.law s (i' hs)⟩

omit [CompleteSpace W] in
theorem seen_held (c01 : c₀ ≤ c₁) {s : ℝ} (hs : s ∈ Icc 0 T) : seen κ c₀ c₁ (hold T c₀ c₁ σ) (hold T c₀ c₁ σc) (hold T c₀ c₁ χ) Ψ s = seen κ c₀ c₁ σ σc χ Ψ s := by
  refine intervalIntegral.integral_congr fun c hc => ?_
  rw [uIcc_of_le c01] at hc
  simp only [wave, hold_eq hs hc]

/-- **In every state without time the amplitude of a story is the same at every size of the sphere**, also if the matter changes the black hole. `Ψ` is any solution of the equation without time, with the whole energy of the matter. The error has the factor `1 / κ`, and the other factors do not grow with `κ`. -/
theorem kept (κ0 : 0 < κ) (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) (so : Timeless κ (total κ e h) T c₀ c₁ Ψ G)
    (ec : ContinuousOn (fun p : ℝ × ℝ => e p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)) (hc : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)) (self : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, adjoint (h s c) = h s c)
    (e₀ : ∀ s ∈ Icc 0 T, χ s c₀ = 0 ∧ χs s c₀ = 0) (e₁ : ∀ s ∈ Icc 0 T, χ s c₁ = 0 ∧ χs s c₁ = 0) :
    ‖seen κ c₀ c₁ σ σc χ Ψ T - seen κ c₀ c₁ σ σc χ Ψ 0‖ ≤
      1 / κ * ((∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖hold T c₀ c₁ χsc s c‖ * ‖Ψ s c‖) + (∫ c in c₀..c₁, ‖hold T c₀ c₁ χc T c‖ * ‖Ψ T c‖) + ∫ c in c₀..c₁, ‖hold T c₀ c₁ χc 0 c‖ * ‖Ψ 0 c‖) := by
  have l : c₀ ∈ Icc c₀ c₁ := left_mem_Icc.mpr c01
  have r : c₁ ∈ Icc c₀ c₁ := right_mem_Icc.mpr c01
  have so' : Timeless κ (total κ (hold T c₀ c₁ e) (hold T c₀ c₁ h)) T c₀ c₁ Ψ G := ⟨so.whole, so.whole', so.along, fun s hs c hc => by
    have := so.inward s hs c hc
    rwa [total, hold_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hc), hold_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hc)]⟩
  have k := kept_plain κ0 T0 c01 (o.held T0 c01) so' (hold_cont T0 c01 ec) (hold_cont T0 c01 hc)
    (fun s hs c hc => by rw [hold_eq (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hc), self s hs c hc])
    (hold_cont T0 c01 o.c_σ) (hold_cont T0 c01 o.c_σs) (hold_cont T0 c01 o.c_σc) (hold_cont T0 c01 o.c_χ) (hold_cont T0 c01 o.c_χs) (hold_cont T0 c01 o.c_χc) (hold_cont T0 c01 o.c_χsc)
    (fun s hs => by rw [hold_eq hs l, hold_eq hs l]; exact e₀ s hs) (fun s hs => by rw [hold_eq hs r, hold_eq hs r]; exact e₁ s hs)
  rwa [seen_held c01 (right_mem_Icc.mpr T0), seen_held c01 (left_mem_Icc.mpr T0)] at k

/-- **The part of a state that lies along the story `χ` is kept.** Take any solution `Ψ` of the equation without time, with the mean energy `κ e` of the matter and the rest `h`, and let `B` be its largest length on the rectangle. The amplitude to find `χ` in `Ψ` is the same at every size `t` of the sphere, up to an error of at most `C B / κ`. The number `C` depends neither on `κ` nor on `Ψ`. So the matter may be as heavy as the black hole allows, and the error still falls like `1 / κ`. -/
def Stays (e : ℝ → ℝ → ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (T c₀ c₁ : ℝ) (σ σc : ℝ → ℝ → ℝ) (χ : ℝ → ℝ → W) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ κ, 0 < κ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ (total κ e h) T c₀ c₁ Ψ G → ∀ B, (∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖Ψ s c‖ ≤ B) →
    ∀ t ∈ Icc 0 T, ‖seen κ c₀ c₁ σ σc χ Ψ t - seen κ c₀ c₁ σ σc χ Ψ 0‖ ≤ C * B / κ

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem line_le {K B c₀ c₁ s : ℝ} (c01 : c₀ ≤ c₁) {f Ψ : ℝ → ℝ → W} (fc : Continuous fun p : ℝ × ℝ => f p.1 p.2) (Ψc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) (K0 : 0 ≤ K)
    (hf : ∀ c ∈ Icc c₀ c₁, ‖f s c‖ ≤ K) (hB : ∀ c ∈ Icc c₀ c₁, ‖Ψ s c‖ ≤ B) : ∫ c in c₀..c₁, ‖f s c‖ * ‖Ψ s c‖ ≤ (c₁ - c₀) * (K * B) := by
  have n : Continuous fun c => ‖f s c‖ * ‖Ψ s c‖ := by
    have := (fc.norm.mul Ψc.norm).comp (Continuous.prodMk_right s)
    exact this
  refine (intervalIntegral.integral_mono_on c01 (n.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun c hc => mul_le_mul (hf c hc) (hB c hc) (norm_nonneg _) K0).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]

/-- **Every story stays.** -/
theorem stays (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc)
    (ec : ContinuousOn (fun p : ℝ × ℝ => e p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)) (hc : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)) (self : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, adjoint (h s c) = h s c)
    (e₀ : ∀ s ∈ Icc 0 T, χ s c₀ = 0 ∧ χs s c₀ = 0) (e₁ : ∀ s ∈ Icc 0 T, χ s c₁ = 0 ∧ χs s c₁ = 0) : Stays e h T c₀ c₁ σ σc χ := by
  have k : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := k.exists_bound_of_continuousOn o.c_χsc
  obtain ⟨N, hN⟩ := k.exists_bound_of_continuousOn o.c_χc
  have p₀ : ((0 : ℝ), c₀) ∈ Icc 0 T ×ˢ Icc c₀ c₁ := ⟨left_mem_Icc.mpr T0, left_mem_Icc.mpr c01⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM _ p₀)
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN _ p₀)
  have l0 : 0 ≤ c₁ - c₀ := sub_nonneg.mpr c01
  refine ⟨(c₁ - c₀) * (T * M + 2 * N), by positivity, fun κ κ0 Ψ G so B hB t ht => ?_⟩
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have j : Icc 0 t ×ˢ Icc c₀ c₁ ⊆ Icc 0 T ×ˢ Icc c₀ c₁ := prod_mono sub Subset.rfl
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.mpr T0) c₀ (left_mem_Icc.mpr c01))
  have so' : Timeless κ (total κ e h) t c₀ c₁ Ψ G := ⟨so.whole, so.whole', fun s hs => so.along s (sub hs), fun s hs => so.inward s ⟨hs.1, hs.2.trans_le ht.2⟩⟩
  have o' := o.short ht.2
  have key := kept κ0 ht.1 c01 o' so' (ec.mono j) (hc.mono j) (fun s hs => self s ⟨hs.1, hs.2.trans_le ht.2⟩) (fun s hs => e₀ s (sub hs)) fun s hs => e₁ s (sub hs)
  have m₁ := hold_cont ht.1 c01 o'.c_χsc
  have m₂ := hold_cont ht.1 c01 o'.c_χc
  have one : ∀ s ∈ Icc 0 t, ∫ c in c₀..c₁, ‖hold t c₀ c₁ χsc s c‖ * ‖Ψ s c‖ ≤ (c₁ - c₀) * (M * B) := fun s hs =>
    line_le c01 m₁ so.whole M0 (fun c hc => by rw [hold_eq hs hc]; exact hM (s, c) ⟨sub hs, hc⟩) (hB s (sub hs))
  have two : ∀ s ∈ Icc 0 t, ∫ c in c₀..c₁, ‖hold t c₀ c₁ χc s c‖ * ‖Ψ s c‖ ≤ (c₁ - c₀) * (N * B) := fun s hs =>
    line_le c01 m₂ so.whole N0 (fun c hc => by rw [hold_eq hs hc]; exact hN (s, c) ⟨sub hs, hc⟩) (hB s (sub hs))
  have all : ∫ s in (0 : ℝ)..t, ∫ c in c₀..c₁, ‖hold t c₀ c₁ χsc s c‖ * ‖Ψ s c‖ ≤ T * ((c₁ - c₀) * (M * B)) := by
    have inn : Continuous fun s => ∫ c in c₀..c₁, ‖hold t c₀ c₁ χsc s c‖ * ‖Ψ s c‖ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => ‖hold t c₀ c₁ χsc s c‖ * ‖Ψ s c‖) (m₁.norm.mul so.whole.norm) _ _
    refine (intervalIntegral.integral_mono_on ht.1 (inn.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) one).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
  have κ1 : 0 ≤ 1 / κ := by positivity
  refine key.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add all (two t (right_mem_Icc.mpr ht.1))) (two 0 (left_mem_Icc.mpr ht.1))) κ1).trans (le_of_eq ?_))
  field_simp
  ring

end rectangle

#print axioms row
#print axioms exchange
#print axioms spin
#print axioms wave_s
#print axioms wave_c
#print axioms waveS_c
#print axioms parts
#print axioms kept_plain
#print axioms hold_eq
#print axioms hold_cont
#print axioms hold_s
#print axioms hold_c
#print axioms Ride.held
#print axioms Ride.short
#print axioms seen_held
#print axioms kept
#print axioms line_le
#print axioms stays
end Heavyroad
