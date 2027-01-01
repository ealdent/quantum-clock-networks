import Amounts

/- **One state, one history, one time: a universe that begins at the size zero.**

In `Twohistories` every state is a mixture of two histories, one in which the universe expands and one in which it contracts, and the two have nothing to do with each other. Here the sizes reach down to zero, and the state has to meet one condition there.

**The setting.** The universe contains some light, `r > 0`. Then `p` stays above zero down to the size zero, and the equation has nothing singular there. The condition is `c Ψ = d Ψ'` at the size zero, with real numbers `c` and `d` that are not both zero. For `d = 0` it says that the state is zero there. This is what DeWitt proposed in 1967. These are the known conditions under which nothing gets lost at the size zero (Lemos 1996).

**What is proved.** The two parts of such a state are equal at the size zero up to a phase `u` (`joined`, `opposite`). So there is one solution `φ` of Schrödinger's equation for *all* times, before and after zero, and the state contains nothing else (`one_history`). The expanding part has the content `φ (τ a)`, the contracting part has `u φ (-τ a)`. Here `τ a` is the time that relativity gives to a body at rest since the size zero. The error is of the order `1 / K`. For every content at the size zero there is such a state (`for_every`).

Questions about the content find `φ` at the two times at which the universe has this size. If the content has a clock that tells `t` from `-t`, a question that asks the clock too finds one moment of the one history. This is a case of `one_history`, because `B` can be any question. See `onestory.py`.

So the contents of the two histories are one solution on the whole line of time. There are three ways to read this, and the theorem does not choose. One universe contracts to the size zero and expands again. Or two universes leave the size zero in opposite directions of time, as Boyle, Finn and Turok proposed in 2018. Or, if `φ` is its own mirror image, the state holds one half of a history twice.

What this does not show. The condition is put in. Without it a state can hold two unrelated histories. The result holds for the order of the factors without a term with `Ψ'`. Other orders have such a term that is singular at the size zero. Nobody knows whether the theory of relativity can be used there at all. Without light `p` is zero at the size zero, and the bounds fail. Which of the two directions is the later one is not said: the state is the same if one calls `-t` the time. -/
namespace Onestory
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Twohistories Everyuniverse Everyage Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {K : ℝ} {p σ : ℝ → ℝ} {Ψ G : ℝ → W}

/-- **If the state is zero at a size, the two parts are opposite there.** -/
theorem opposite {b : ℝ} (σ0 : σ b = 0) (zero : Ψ b = 0) : shrinking K p σ Ψ G b = -growing K p σ Ψ G b := by
  rw [shrinking, growing, σ0, neg_zero, zero, smul_zero, zero_sub, zero_add, smul_neg, smul_neg]

/-- The number by which one divides is not zero. -/
theorem not_zero {s r c d : ℝ} (s0 : 0 < s) (r0 : 0 < r) (some : c ≠ 0 ∨ d ≠ 0) : (s * d : ℂ) + Complex.I * (r * c : ℂ) ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  rcases some with h | h
  · exact h (h2.resolve_left r0.ne')
  · exact h (h1.resolve_left s0.ne')

omit [InnerProductSpace ℂ W] in
/-- Dividing an equation between two states by a number. -/
theorem solve [NormedSpace ℂ W] {z w : ℂ} {X Y : W} (z0 : z ≠ 0) (key : z • X = w • Y) : X = (w / z) • Y := by
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ z0, one_smul]

/-- **Every condition at a size that fixes the ratio of the state and its slope joins the two parts.** The ratio is a real number or infinite. Then the two parts differ only by the phase `u`. -/
theorem joined {b : ℝ} (K0 : 0 < K) (p0 : 0 < p b) (σ0 : σ b = 0) {c d : ℝ} (some : c ≠ 0 ∨ d ≠ 0) (edge : (c : ℂ) • Ψ b = (d : ℂ) • G b) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ shrinking K p σ Ψ G b = u • growing K p σ Ψ G b := by
  have s0 : 0 < √(p b) := Real.sqrt_pos.mpr p0
  obtain ⟨s, hs⟩ : ∃ s, s = √(p b) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (K * √(p b))⁻¹ := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  rw [← hs] at s0
  have z0 := not_zero s0 r0 some
  have conj : (starRingEnd ℂ) ((s * d : ℂ) + Complex.I * (r * c : ℂ)) = (s * d : ℂ) - Complex.I * (r * c : ℂ) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  refine ⟨((s * d : ℂ) - Complex.I * (r * c : ℂ)) / ((s * d : ℂ) + Complex.I * (r * c : ℂ)), ?_, ?_⟩
  · rw [norm_div, ← conj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr z0)]
  have key : ((s * d : ℂ) + Complex.I * (r * c : ℂ)) • ((s : ℂ) • Ψ b - (Complex.I * (r : ℂ)) • G b) = ((s * d : ℂ) - Complex.I * (r * c : ℂ)) • ((s : ℂ) • Ψ b + (Complex.I * (r : ℂ)) • G b) := by
    have e1 : ((s * d : ℂ) + Complex.I * (r * c : ℂ)) • ((s : ℂ) • Ψ b - (Complex.I * (r : ℂ)) • G b) - ((s * d : ℂ) - Complex.I * (r * c : ℂ)) • ((s : ℂ) • Ψ b + (Complex.I * (r : ℂ)) • G b) = (2 * Complex.I * r * s) • ((c : ℂ) • Ψ b - (d : ℂ) • G b) := by
      match_scalars <;> ring
    rw [edge, sub_self, smul_zero] at e1
    exact sub_eq_zero.mp e1
  rw [shrinking, growing, σ0, neg_zero, ← hr, ← hs]
  have solved : (s : ℂ) • Ψ b - (Complex.I * (r : ℂ)) • G b = (((s * d : ℂ) - Complex.I * (r * c : ℂ)) / ((s * d : ℂ) + Complex.I * (r * c : ℂ))) • ((s : ℂ) • Ψ b + (Complex.I * (r : ℂ)) • G b) := solve z0 key
  rw [solved]
  generalize (s : ℂ) • Ψ b + (Complex.I * (r : ℂ)) • G b = X
  simp only [smul_smul]
  congr 1
  ring

variable [CompleteSpace W] {r m k e β : ℝ} {H : W →L[ℂ] W}

/-- **There is such a state for every content.** Whatever the content `x` is at the size zero, a state that meets the condition contains it. -/
theorem for_every (K0 : 0 < K) (β0 : 0 < β) (pos : ∀ a ∈ Icc 0 β, 0 < friedmann r m k e a) {c d : ℝ} (some : c ≠ 0 ∨ d ≠ 0) (x : W) :
    ∃ Ψ G : ℝ → W, Timeless K (speed r m k e) (filled H 0) 0 β Ψ G ∧ (c : ℂ) • Ψ 0 = (d : ℂ) • G 0 ∧ growing K (speed r m k e) (phase r m k e 0) Ψ G 0 = x := by
  have p0 : 0 < speed r m k e 0 := Real.sqrt_pos.mpr (pos 0 (left_mem_Icc.mpr β0.le))
  obtain ⟨s, hs⟩ : ∃ s, s = √(speed r m k e 0) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (K * √(speed r m k e 0))⁻¹ := ⟨_, rfl⟩
  have s0 : 0 < s := hs ▸ Real.sqrt_pos.mpr p0
  have q0 : 0 < q := by rw [hq, ← hs]; positivity
  have z0 := not_zero s0 q0 some
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (s * d : ℂ) + Complex.I * (q * c : ℂ) := ⟨_, rfl⟩
  rw [← hz] at z0
  obtain ⟨Ψ, G, Ψ0, G0, o⟩ := there_are K (fried_cont r m k e) (h := filled H 0) ((continuous_id.smul continuous_const).add continuous_const) (p := speed r m k e) (α := 0) (β := β) (fun a ha => Real.sq_sqrt (pos a ha).le) ((d * 2 / z : ℂ) • x) ((c * 2 / z : ℂ) • x)
  refine ⟨Ψ, G, o, ?_, ?_⟩
  · rw [Ψ0, G0, smul_smul, smul_smul]
    congr 1
    ring
  · rw [growing, show phase r m k e 0 0 = 0 from intervalIntegral.integral_same, mul_zero, ← hq, ← hs, Ψ0, G0]
    have one : turn 0 = 1 := by simp [turn]
    rw [one, one_smul, smul_smul, smul_smul, ← add_smul, smul_smul]
    have e : (1 / 2 : ℂ) * ((s : ℂ) * (d * 2 / z) + Complex.I * (q : ℂ) * (c * 2 / z)) = 1 := by
      field_simp
      rw [hz]
      ring
    rw [e, one_smul]

omit [CompleteSpace W] in
/-- The story of a body alone. -/
theorem alone {φ : ℝ → W} (law : ∀ t, HasDerivAt φ (-(Complex.I • H (φ t))) t) : Story H 0 (fun s _ => φ s) (fun s _ => -(Complex.I • H (φ s))) (fun _ _ => 0) where
  ages := fun s _ => law s
  flies := fun s t => hasDerivAt_const t _
  cont := continuous_const
  law_s := fun _ _ => rfl
  law_t := fun _ _ => by rw [ContinuousLinearMap.zero_apply, smul_zero, neg_zero]

/-- A time that grows with the size as relativity says, counted from the size zero, and the same for light. -/
theorem ages (β0 : 0 < β) (pos : ∀ a ∈ Icc 0 β, 0 < friedmann r m k e a) : ∃ τ η : ℝ → ℝ, τ 0 = 0 ∧ η 0 = 0 ∧ (∀ a ∈ Icc 0 β, HasDerivAt τ (a / speed r m k e a) a) ∧ ∀ a ∈ Icc 0 β, HasDerivAt η (1 / speed r m k e a) a := by
  obtain ⟨b, hb, low'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr β0.le) ((speed_cont r m k e).continuousOn (s := Icc 0 β))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = speed r m k e b := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ Real.sqrt_pos.mpr (pos b hb)
  have low : ∀ a ∈ Icc 0 β, δ ≤ speed r m k e a := fun a ha => hδ ▸ low' ha
  have each : ∀ g : ℝ → ℝ, Continuous g → ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ ∀ a ∈ Icc 0 β, HasDerivAt τ (g a / speed r m k e a) a := fun g hg => by
    have cont : Continuous fun s => g s / max (speed r m k e s) δ := hg.div ((speed_cont r m k e).max continuous_const) fun t => (lt_max_of_lt_right δ0).ne'
    refine ⟨fun a => ∫ s in (0 : ℝ)..a, g s / max (speed r m k e s) δ, intervalIntegral.integral_same, fun a ha => ?_⟩
    have := intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 a) (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
    rwa [max_eq_left (low a ha)] at this
  obtain ⟨τ, τ0, dτ⟩ := each id continuous_id
  obtain ⟨η, η0, dη⟩ := each (fun _ => 1) continuous_const
  exact ⟨τ, η, τ0, η0, dτ, dη⟩

/-- **One state, one history, one time.** The universe contains light, so that `p` is above zero down to the size zero, and a body at rest with the inner energy `H`. The state meets a real condition `c Ψ = d Ψ'` at the size zero. Then there is one solution `φ` of Schrödinger's equation for all times, and the state contains nothing else. In the expanding part the body at the size `a` is in the state `φ (τ a)`, in the contracting part it is in the state `φ (-τ a)`, where `τ a` is the time of relativity since the size zero. Each question `B` about the content, asked through a smooth window `f` for the size, finds `φ` at these two times. `C` depends neither on the state nor on `K`. -/
theorem one_history (β0 : 0 < β) (pos : ∀ a ∈ Icc 0 β, 0 < friedmann r m k e a) (sH : adjoint H = H) {f f₁ : ℝ → ℝ} (df : ∀ a ∈ Icc 0 β, HasDerivAt f (f₁ a) a) (cf : ContinuousOn f₁ (Icc 0 β)) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ (∀ a ∈ Icc 0 β, HasDerivAt τ (a / speed r m k e a) a) ∧
      ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ G : ℝ → W, Timeless K (speed r m k e) (filled H 0) 0 β Ψ G → ∀ c d : ℝ, c ≠ 0 ∨ d ≠ 0 → (c : ℂ) • Ψ 0 = (d : ℂ) • G 0 →
        ∃ φ : ℝ → W, ∃ u : ℂ, ‖u‖ = 1 ∧ (∀ t, HasDerivAt φ (-(Complex.I • H (φ t))) t) ∧
          (∀ a ∈ Icc 0 β, ‖growing K (speed r m k e) (phase r m k e 0) Ψ G a - φ (τ a)‖ ^ 2 ≤ C / K ^ 2 * ‖φ 0‖ ^ 2 ∧ ‖shrinking K (speed r m k e) (phase r m k e 0) Ψ G a - u • φ (-τ a)‖ ^ 2 ≤ C / K ^ 2 * ‖φ 0‖ ^ 2) ∧
          ∀ B : W →L[ℂ] W, |(∫ a in (0 : ℝ)..β, f a * ‖B (Ψ a)‖ ^ 2) - ∫ a in (0 : ℝ)..β, f a / speed r m k e a * (‖B (φ (τ a))‖ ^ 2 + ‖B (φ (-τ a))‖ ^ 2)| ≤ C / K * ‖B‖ ^ 2 * ‖φ 0‖ ^ 2 := by
  obtain ⟨δ, P, P₂, M, M₁, K₀, δ0, K00, c⟩ := calm β0 le_rfl pos sH (L := 0) (map_zero _)
  obtain ⟨τ, η, τ0, η0, dτ, dη⟩ := ages β0 pos
  have f' : ContinuousOn f (Icc 0 β) := fun a ha => (df a ha).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn f'
  obtain ⟨A₁, hA₁⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = number δ P P₂ M M₁ (speed r m k e 0) (β - 0) (P / δ * β - P / δ * 0) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = blur δ P P₂ M M₁ (speed r m k e 0) (β - 0) (P / δ * β - P / δ * 0) A A₁ := ⟨_, rfl⟩
  refine ⟨τ, τ0, dτ, 2 * max C₁ C₂, K₀, K00, fun K hK Ψ G o c' d' some edge => ?_⟩
  have q := c K hK
  have K0 := q.K0
  have sp0 : 0 < speed r m k e 0 := q.pos (left_mem_Icc.mpr β0.le)
  obtain ⟨u, u1, ju⟩ := joined (σ := phase r m k e 0) K0 sp0 intervalIntegral.integral_same some edge
  obtain ⟨φ, φ0, hφ⟩ := Solve.exists_start (A := fun _ => (-(Complex.I • H) : W →L[ℂ] W).restrictScalars ℝ) (fun _ => continuous_const) (growing K (speed r m k e) (phase r m k e 0) Ψ G 0)
  have law : ∀ t, HasDerivAt φ (-(Complex.I • H (φ t))) t := hφ
  have law' : ∀ t, HasDerivAt (fun t => u • φ t) (-(Complex.I • H (u • φ t))) t := fun t => ((law t).const_smul u).congr_deriv (by rw [map_smul, smul_neg, smul_comm])
  have wt : weight (growing K (speed r m k e) (phase r m k e 0) Ψ G) (shrinking K (speed r m k e) (phase r m k e 0) Ψ G) 0 = 2 * ‖φ 0‖ ^ 2 := by
    rw [weight, ju, norm_smul, u1, one_mul, φ0]
    ring
  have s1 : φ (τ 0) = growing K (speed r m k e) (phase r m k e 0) Ψ G 0 := by rw [τ0, φ0]
  have s2 : u • φ (-τ 0) = shrinking K (speed r m k e) (phase r m k e 0) Ψ G 0 := by rw [τ0, neg_zero, φ0, ju]
  have up : ∀ n : ℝ, n ≤ max C₁ C₂ → ∀ j : ℕ, n / K ^ j * (2 * ‖φ 0‖ ^ 2) ≤ 2 * max C₁ C₂ / K ^ j * ‖φ 0‖ ^ 2 := fun n hn j => by
    have := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2 * ‖φ 0‖ ^ 2 / K ^ j)
    calc n / K ^ j * (2 * ‖φ 0‖ ^ 2) = n * (2 * ‖φ 0‖ ^ 2 / K ^ j) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have move1 : ∀ a ∈ Icc 0 β, HasDerivAt (fun a => φ (τ a)) (-(Complex.I • pull (speed r m k e) (filled H 0) a (φ (τ a)))) a := fun a ha => story_moves (alone law) (dτ a ha) (dη a ha)
  have move2 : ∀ a ∈ Icc 0 β, HasDerivAt (fun a => u • φ (-τ a)) (Complex.I • pull (speed r m k e) (filled H 0) a (u • φ (-τ a))) a := fun a ha => by
    have := HasDerivAt.scomp a (law' (-τ a)) (dτ a ha).neg
    refine this.congr_deriv ?_
    rw [pull, filled, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, add_zero]
    simp only [← Complex.coe_smul, smul_neg, smul_smul, neg_smul, neg_neg, map_smul]
    match_scalars
    ring
  refine ⟨φ, u, u1, law, fun a ha => ⟨?_, ?_⟩, fun B => ?_⟩
  · have := time_comes_out β0 q o dτ dη (alone law) s1 ha
    rw [wt, ← hC₁] at this
    exact this.trans (up C₁ (le_max_left _ _) 2)
  · have := time_comes_out_too β0 q o dτ dη (alone law') s2 ha
    rw [wt, ← hC₁] at this
    exact this.trans (up C₁ (le_max_left _ _) 2)
  · have := mixture β0 q o B df cf hA hA₁ s1 s2 move1 move2
    rw [wt, ← hC₂] at this
    have same : ∀ a, ‖B (u • φ (-τ a))‖ = ‖B (φ (-τ a))‖ := fun a => by rw [map_smul, norm_smul, u1, one_mul]
    simp only [same] at this
    refine this.trans ?_
    have h := mul_le_mul_of_nonneg_left (up C₂ (le_max_right _ _) 1) (sq_nonneg ‖B‖)
    rw [pow_one] at h
    linarith

#print axioms opposite
#print axioms not_zero
#print axioms solve
#print axioms joined
#print axioms for_every
#print axioms alone
#print axioms ages
#print axioms one_history
end Onestory
