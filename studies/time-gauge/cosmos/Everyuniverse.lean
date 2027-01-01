import Everysize
import Smoothstory
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- **In every state of the universe, bodies age by the time of relativity and light by conformal time.**

The content is bodies at rest with the inner energy `H` and light with the energy `L`. For conformal time their energy is `a H + L` (`filled`).

**What is proved.** In every solution of the equation without time, the expanding part at the size `a` holds the bodies at the age `τ a` and the light at the age `η a` (`time_comes_out`). The slopes of these ages are `a / p` and `1 / p`. The first is the time that relativity gives a body at rest. Put the other way round, the size as a function of this time obeys Friedmann's equation (`relativity`). Against the bodies, the light runs at the rate `1 / a`, so light from the past arrives with a longer wave (`redshift`). The contracting part has the same ages with the opposite sign (`time_comes_out_too`). The error is the one of `Everysize`.

Three more facts show that little depends on how the equation is written. There is a solution for every start (`there_are`). An energy that is the same for all states of the content can be counted in Friedmann's equation or in the content (`regroup`). Other orders of the size and its momentum change the energy only by a number of the order `1 / K` (`any_order`). And each quantity of the content that never changes splits the state into states that are again solutions (`sector`).

What this does not show. That a body at rest has the energy `a H` for conformal time is taken from relativity. So the rate of the clocks is put in. What comes out is that a state without time has the content at these ages. The story with two ages needs bodies and light that do not act on each other. `Everysize` has no such condition. -/
namespace Everyuniverse
open scoped InnerProductSpace
open Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The equation has a solution for every start: any state and any slope at any size. -/
theorem there_are [CompleteSpace W] (K : ℝ) {u : ℝ → ℝ} (uc : Continuous u) {h : ℝ → W →L[ℂ] W} (hc : Continuous h) {p : ℝ → ℝ} {α β : ℝ} (hp : ∀ a ∈ Icc α β, p a ^ 2 = u a) (x y : W) :
    ∃ Ψ G : ℝ → W, Ψ α = x ∧ G α = y ∧ Timeless K p h α β Ψ G := by
  let A : ℝ → W × W →L[ℝ] W × W := fun t => (snd ℝ W W).prod (-((K ^ 2 * u (t + α)) • fst ℝ W W + (2 * K) • ((h (t + α)).restrictScalars ℝ).comp (fst ℝ W W)))
  obtain ⟨f, f0, hf⟩ := Solve.exists_start (A := A) (fun z => by
    have a : Continuous fun t : ℝ => h (t + α) z.1 := (hc.comp (continuous_id.add continuous_const)).clm_apply continuous_const
    have b : Continuous fun t : ℝ => u (t + α) := uc.comp (continuous_id.add continuous_const)
    exact continuous_const.prodMk (((continuous_const.mul b).smul continuous_const).add (a.const_smul _)).neg) (x, y)
  refine ⟨fun a => (f (a - α)).1, fun a => (f (a - α)).2, by simp [f0], by simp [f0], fun a _ => ?_, fun a ha => ?_⟩
  · exact (Smoothstory.through (fst ℝ W W) (hf (a - α))).comp_sub_const a α
  · refine ((Smoothstory.through (snd ℝ W W) (hf (a - α))).comp_sub_const a α).congr_deriv ?_
    show -((K ^ 2 * u (a - α + α)) • (f (a - α)).1 + (2 * K) • h (a - α + α) (f (a - α)).1) = _
    rw [sub_add_cancel, hp a ha]

/-- **Only the sum of `p²` and the content's energy matters.** An energy `e` that is the same for every state of the content can be counted in `p²` or in `h`. So the mean energy of the content belongs to Friedmann's equation, and only what differs from it turns the content. -/
theorem regroup {K : ℝ} (K0 : 0 < K) {p r e : ℝ → ℝ} {h : ℝ → W →L[ℂ] W} {α β : ℝ} {Ψ G : ℝ → W} (o : Timeless K p h α β Ψ G) (move : ∀ a ∈ Icc α β, r a ^ 2 = p a ^ 2 + 2 / K * e a) :
    Timeless K r (fun a => h a - e a • 1) α β Ψ G where
  slope := o.slope
  law a ha := (o.law a ha).congr_deriv (by
    rw [move a ha, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_sub, smul_smul, neg_inj, mul_add, add_smul, show K ^ 2 * (2 / K * e a) = 2 * K * e a by field_simp]
    abel)

/-- **The order of the factors does not matter.** The size and its momentum do not commute, so other orders of them in the equation are possible. They add a term `b (a) Ψ'`. With `w' = (b / 2) w` the state `w Ψ` obeys the equation without this term, and the energy of the content changes only by the number `-(b' / 2 + b² / 4) / (2 K)`. This number is the same for all states of the content and goes to zero for large `K`. -/
theorem any_order {K : ℝ} (K0 : 0 < K) {p b b₁ w : ℝ → ℝ} {h : ℝ → W →L[ℂ] W} {α β : ℝ} {Ψ G : ℝ → W} (slope : ∀ a ∈ Icc α β, HasDerivAt Ψ (G a) a) (law : ∀ a ∈ Icc α β, HasDerivAt G (-(b a • G a + ((K ^ 2 * p a ^ 2 : ℝ) • Ψ a + (2 * K : ℝ) • h a (Ψ a)))) a)
    (db : ∀ a ∈ Icc α β, HasDerivAt b (b₁ a) a) (dw : ∀ a ∈ Icc α β, HasDerivAt w (b a / 2 * w a) a) :
    Timeless K p (fun a => h a - ((b₁ a / 2 + b a ^ 2 / 4) / (2 * K)) • 1) α β (fun a => w a • Ψ a) (fun a => w a • (G a + (b a / 2) • Ψ a)) where
  slope a ha := ((dw a ha).smul (slope a ha)).congr_deriv (by
    rw [smul_add, smul_smul]
    congr 2
    ring)
  law a ha := ((dw a ha).smul ((law a ha).add (((db a ha).div_const 2).smul (slope a ha)))).congr_deriv (by
    have sm : ∀ (c : ℝ) (x : W), h a (c • x) = c • h a x := fun c x => by rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, sm]
    simp only [Pi.add_apply, Pi.smul_apply']
    match_scalars
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1))

/-- **A quantity of the content that never changes splits the state exactly.** `Q` picks the states of the content with one value of such a quantity, for example one number of atoms. Then `Q Ψ` is itself a state without time of a universe. Together with `regroup`, each amount of matter has its own universe with its own history. -/
theorem sector {K : ℝ} {p : ℝ → ℝ} {h : ℝ → W →L[ℂ] W} {α β : ℝ} {Ψ G : ℝ → W} (Q : W →L[ℂ] W) (same : ∀ a ∈ Icc α β, ∀ x, Q (h a x) = h a (Q x)) (o : Timeless K p h α β Ψ G) :
    Timeless K p h α β (fun a => Q (Ψ a)) (fun a => Q (G a)) where
  slope a ha := Smoothstory.through (Q.restrictScalars ℝ) (o.slope a ha)
  law a ha := (Smoothstory.through (Q.restrictScalars ℝ) (o.law a ha)).congr_deriv (by
    show Q _ = _
    rw [map_neg, map_add, ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul, same a ha])

/-- The content: bodies at rest with the inner energy `H`, and light with the energy `L` for conformal time. -/
noncomputable def filled (H L : W →L[ℂ] W) (a : ℝ) : W →L[ℂ] W := a • H + L

/-- The story of a content in which the bodies have the age `s` and the light the age `t`. Both obey Schrödinger's equation in their own time. -/
structure Story (H L : W →L[ℂ] W) (φ φs φt : ℝ → ℝ → W) : Prop where
  ages : ∀ s t, HasDerivAt (fun s => φ s t) (φs s t) s
  flies : ∀ s t, HasDerivAt (φ s) (φt s t) t
  cont : Continuous fun q : ℝ × ℝ => φt q.1 q.2
  law_s : ∀ s t, φs s t = -(Complex.I • H (φ s t))
  law_t : ∀ s t, φt s t = -(Complex.I • L (φ s t))

/-- The chain rule for two times that both depend on the size. -/
theorem follow {φ φs φt : ℝ → ℝ → W} (ds : ∀ s t, HasDerivAt (fun s => φ s t) (φs s t) s) (dt : ∀ s t, HasDerivAt (φ s) (φt s t) t) (cc : Continuous fun q : ℝ × ℝ => φt q.1 q.2) {τ η : ℝ → ℝ} {τ' η' a : ℝ} (hτ : HasDerivAt τ τ' a) (hη : HasDerivAt η η' a) :
    HasDerivAt (fun a => φ (τ a) (η a)) (τ' • φs (τ a) (η a) + η' • φt (τ a) (η a)) a := by
  have rest : HasDerivAt (fun u => φ (τ u) (η u) - φ (τ u) (η a) - (η u - η a) • φt (τ a) (η a)) 0 a := by
    have o : (fun u => φ (τ u) (η u) - φ (τ u) (η a) - (η u - η a) • φt (τ a) (η a)) =o[𝓝 a] fun u => η u - η a := by
      rw [Asymptotics.isLittleO_iff]
      intro δ δ0
      have e : ∀ᶠ p : ℝ × ℝ in 𝓝 (τ a, η a), ‖φt p.1 p.2 - φt (τ a) (η a)‖ < δ := by
        have c : Continuous fun p : ℝ × ℝ => ‖φt p.1 p.2 - φt (τ a) (η a)‖ := (cc.sub continuous_const).norm
        exact (c.tendsto (τ a, η a)).eventually (Iio_mem_nhds (by simpa using δ0))
      obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff_ball.mp e
      filter_upwards [hτ.continuousAt.eventually (Metric.ball_mem_nhds (τ a) ρ0), hη.continuousAt.eventually (Metric.ball_mem_nhds (η a) ρ0)] with u hu hmu
      exact Smoothstory.near_line (dt (τ u)) (fun n hn => (hρ (τ u, n) (by rw [← ball_prod_same]; exact ⟨hu, hn⟩)).le) hmu
    rw [hasDerivAt_iff_isLittleO]
    simpa using o.trans_isBigO hη.isBigO_sub
  have line : HasDerivAt (fun u => (η u - η a) • φt (τ a) (η a)) (η' • φt (τ a) (η a)) a := (hη.sub_const (η a)).smul_const _
  have first : HasDerivAt (fun u => φ (τ u) (η a)) (τ' • φs (τ a) (η a)) a := HasDerivAt.scomp (g₁ := fun s => φ s (η a)) a (ds (τ a) (η a)) hτ
  refine ((rest.add line).add first).congr_deriv (by rw [zero_add, add_comm]) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]
  abel

/-- **Bodies age by the time of relativity and light by conformal time.** The function `τ` is the time that passes for a body at rest in a universe that expands as Friedmann's equation says, and `η` is conformal time. -/
theorem story_moves {H L : W →L[ℂ] W} {φ φs φt : ℝ → ℝ → W} (st : Story H L φ φs φt) {p τ η : ℝ → ℝ} {a : ℝ} (dτ : HasDerivAt τ (a / p a) a) (dη : HasDerivAt η (1 / p a) a) :
    HasDerivAt (fun a => φ (τ a) (η a)) (-(Complex.I • pull p (filled H L) a (φ (τ a) (η a)))) a := by
  refine (follow st.ages st.flies st.cont dτ dη).congr_deriv ?_
  rw [st.law_s, st.law_t, pull, filled, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  simp only [← Complex.coe_smul, smul_neg, smul_add, smul_smul]
  match_scalars <;> ring

/-- The right side of Friedmann's equation, times the fourth power of the size: light, matter at rest, the curvature of space and the energy of empty space. -/
noncomputable def friedmann (r m k e a : ℝ) : ℝ := r + m * a + k * a ^ 2 + e * a ^ 4

/-- **The time that the bodies show is the one of relativity.** Let `s` be the size as a function of the time `τ` that passes for a body at rest. Then `s` obeys Friedmann's equation: the square of the rate of expansion is `r / s⁴ + m / s³ + k / s² + e`. The unit of time is the inverse of today's rate. -/
theorem relativity {r m k e : ℝ} {p τ s : ℝ → ℝ} {t : ℝ} (s0 : 0 < s t) (p0 : 0 < p (s t)) (hp : p (s t) ^ 2 = friedmann r m k e (s t)) (dτ : HasDerivAt τ (s t / p (s t)) (s t)) (inverse : ∀ᶠ u in 𝓝 t, τ (s u) = u) {s' : ℝ} (ds : HasDerivAt s s' t) :
    (s' / s t) ^ 2 = r / s t ^ 4 + m / s t ^ 3 + k / s t ^ 2 + e := by
  have c := (dτ.comp t ds).unique ((hasDerivAt_id t).congr_of_eventuallyEq inverse)
  have e1 : s' = p (s t) / s t := by
    field_simp at c ⊢
    linarith
  rw [e1, div_div, div_pow, hp, friedmann]
  field_simp

/-- **Light from the past arrives with a longer wave.** The rate of light against the rate of a body at rest is the inverse of the size. -/
theorem redshift {p τ η : ℝ → ℝ} {a : ℝ} (a0 : 0 < a) (p0 : 0 < p a) (dτ : HasDerivAt τ (a / p a) a) (dη : HasDerivAt η (1 / p a) a) : deriv η a / deriv τ a = 1 / a := by
  rw [dτ.deriv, dη.deriv]
  field_simp

variable [CompleteSpace W] {K α β δ P P₂ M M₁ : ℝ} {p p₁ p₂ σ l l₁ : ℝ → ℝ} {Ψ G : ℝ → W}

/-- **In every state of the universe the bodies age by the time of relativity while it expands.** `Ψ` is any solution of the equation without time. Take the content that its expanding part has at the first size, and let it follow Schrödinger's equation, the bodies for the time `τ` of relativity and the light for conformal time `η`. At every size this is what the expanding part of `Ψ` contains, up to an error of the order `1 / K`. -/
theorem time_comes_out (ab : α < β) {H L : W →L[ℂ] W} {h₁ : ℝ → W →L[ℂ] W} (q : Calm K p p₁ p₂ σ l l₁ (filled H L) h₁ α β δ P P₂ M M₁) (o : Timeless K p (filled H L) α β Ψ G) {τ η : ℝ → ℝ}
    (dτ : ∀ a ∈ Icc α β, HasDerivAt τ (a / p a) a) (dη : ∀ a ∈ Icc α β, HasDerivAt η (1 / p a) a) {φ φs φt : ℝ → ℝ → W} (st : Story H L φ φs φt) (start : φ (τ α) (η α) = growing K p σ Ψ G α) {a : ℝ} (ha : a ∈ Icc α β) :
    ‖growing K p σ Ψ G a - φ (τ a) (η a)‖ ^ 2 ≤ number δ P P₂ M M₁ (p α) (β - α) (l β - l α) / K ^ 2 * weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) α :=
  expands ab q o start (fun a ha => story_moves st (dτ a ha) (dη a ha)) ha

/-- **And by the same time while it contracts.** In this part the sizes come in the opposite order, so the time that passes up to the size `a` is `-τ a`. -/
theorem time_comes_out_too (ab : α < β) {H L : W →L[ℂ] W} {h₁ : ℝ → W →L[ℂ] W} (q : Calm K p p₁ p₂ σ l l₁ (filled H L) h₁ α β δ P P₂ M M₁) (o : Timeless K p (filled H L) α β Ψ G) {τ η : ℝ → ℝ}
    (dτ : ∀ a ∈ Icc α β, HasDerivAt τ (a / p a) a) (dη : ∀ a ∈ Icc α β, HasDerivAt η (1 / p a) a) {φ φs φt : ℝ → ℝ → W} (st : Story H L φ φs φt) (start : φ (-τ α) (-η α) = shrinking K p σ Ψ G α) {a : ℝ} (ha : a ∈ Icc α β) :
    ‖shrinking K p σ Ψ G a - φ (-τ a) (-η a)‖ ^ 2 ≤ number δ P P₂ M M₁ (p α) (β - α) (l β - l α) / K ^ 2 * weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) α :=
  contracts ab q o start (fun a ha => by
    have m := follow st.ages st.flies st.cont (dτ a ha).neg (dη a ha).neg
    refine m.congr_deriv ?_
    rw [st.law_s, st.law_t, pull, filled, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    simp only [← Complex.coe_smul, smul_neg, smul_add, smul_smul, neg_smul, neg_neg]
    match_scalars <;> ring) ha

#print axioms there_are
#print axioms regroup
#print axioms any_order
#print axioms sector
#print axioms follow
#print axioms story_moves
#print axioms relativity
#print axioms redshift
#print axioms time_comes_out
#print axioms time_comes_out_too
end Everyuniverse
