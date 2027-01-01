import Mixedanswers
import Heavyinside

/- **A state without time whose edges are a sum of quick waves is a mixture of insides that are filled with matter at rest, and in each of them a body shows the proper time of relativity.**

The inside of a black hole is filled evenly with matter at rest, as in `Heavyinside`. The matter changes the path of the black hole. In it there is a body at rest with the inner energy `H`, for example an atom or a clock. By itself it follows the law `U`.

**The states.** Choose finitely many different numbers `q i > 0`, and for each of them any smooth family `ξ i n` of states of the body, one for each mass `n` of the black hole. Each pair gives a quick wave. The state without time is the sum of these waves on two edges of the rectangle of sizes.

**What is proved** (`mixed_clocks`). Ask any question `A` about the body, together with any ranges of the two sizes of space. The answer is the sum over the waves `i`. In each of them the body is in the state `U τ (ξ i n)`. Here `τ` is the proper time of relativity since the sphere had its largest size, in the space that belongs to the wave `i` and goes through these sizes, and `n` is its mass. The error is at most `C ‖A‖ / κ`. Such states exist for every `κ` (`there_are`).

So for these states the time of relativity comes out of the state and of the equation without time. It is not put into the question. At the same sizes of space the age of the body is another one in each of the waves, so the whole state has no single time.

What this does not show. What `Mixedanswers` and `Heavyinside` list. -/
namespace Mixeddust
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Heavyroad Mixedholes Dustroad Heavyinside Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- At the same sizes of space two different numbers `q` give different momenta. -/
theorem phaseC_differ {μ q p r s c : ℝ} (μ0 : 0 ≤ μ) (q0 : 0 < q) (p0 : 0 < p) (w : Dustroad.Within μ r s c) (ne : q ≠ p) : phaseC μ q r s c ≠ phaseC μ p r s c := by
  intro e
  have a := speed_spec μ0 q0 w
  have b := speed_spec μ0 p0 w
  have t : speed μ q r s c = speed μ p r s c := (div_left_inj' (stretch_pos w).ne').mp e
  have k : Dustroad.pull μ q (speed μ q r s c) = Dustroad.pull μ p (speed μ q r s c) := by rw [a.2, t, b.2]
  unfold Dustroad.pull at k
  exact ne (mul_right_cancel₀ a.1.ne' (add_left_cancel k))

variable [CompleteSpace W] {ι : Type*} {μ r T c₀ c₁ : ℝ} {q : ι → ℝ} {H : W →L[ℂ] W} {U : ℝ → W →L[ℂ] W} {ξ ξ₁ ξ₂ : ι → ℝ → W}

theorem dust_filling (hH : adjoint H = H) (μ0 : 0 ≤ μ) (c0 : 0 < c₀) (Tr : T < r) (small : μ ^ 2 * r < c₀) (c₁ : ℝ) :
    Filling (dust μ r) (fun s c => μ * (-((r - s) / c ^ 2) / (2 * √((r - s) / c)))) (rest r H) (fun s c => (-((r - s) / c ^ 2) / (2 * √((r - s) / c))) • H) T c₀ c₁ (1 - μ * √(r / c₀)) := by
  have pos : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, 0 < r - s ∧ 0 < c := fun s hs c hc => ⟨by linarith [hs.2], c0.trans hc.1⟩
  exact ⟨continuousOn_const.mul (root_cont c0), continuousOn_const.mul (root_cont' c0 Tr), (root_cont c0).smul continuousOn_const, (root_cont' c0 Tr).smul continuousOn_const,
    fun s hs c hc => (root_slope (pos s hs c hc).1 (pos s hs c hc).2).const_mul μ, fun s hs c hc => (root_slope (pos s hs c hc).1 (pos s hs c hc).2).smul_const H,
    fun s _ c _ => rest_self hH r s c, fun s hs c hc => (room μ0 c0 Tr small).2 s hs c hc.1⟩

omit [CompleteSpace W] in
/-- The stories of the body in these black holes are a family with different momenta. -/
theorem dust_family (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) (μ0 : 0 ≤ μ) (q0 : ∀ i, 0 < q i) (diff : Function.Injective q) (c0 : 0 < c₀) (Tr : T < r) (small : μ ^ 2 * r < c₀)
    (ξc : ∀ i, Continuous (ξ₂ i)) (d : ∀ i n, HasDerivAt (ξ i) (ξ₁ i n) n) (d₁ : ∀ i n, HasDerivAt (ξ₁ i) (ξ₂ i n) n) :
    ∃ (σsc σcc : ι → ℝ → ℝ → ℝ) (χs χc χsc : ι → ℝ → ℝ → W),
      Family (dust μ r) (rest r H) T c₀ c₁ (fun i => phase μ (q i) r) (fun i => phaseS μ (q i) r) (fun i => phaseC μ (q i) r) σsc σcc (fun i => told μ (q i) r U (ξ i)) χs χc χsc := by
  have w : ∀ p ∈ Icc 0 T ×ˢ Icc c₀ c₁, Dustroad.Within μ r p.1 p.2 := fun p hp => within_of μ0 c0 Tr small hp.1 hp.2.1
  choose σsc χs χc χsc o _ _ using fun i => ride (T := T) (c₁ := c₁) μ0 (q0 i) c0 Tr small Ut (ξc i) (d i) (d₁ i)
  choose σcc cc dc using fun i => slope_of (F := phaseC μ (q i) r) (S := Icc 0 T ×ˢ Icc c₀ c₁) fun p hp => (speed_at μ0 (q0 i) (w p hp)).div (stretch_at (w p hp)) (stretch_pos (w p hp)).ne'
  exact ⟨σsc, σcc, χs, χc, χsc, o, cc, fun i s hs c hc => dc i s c ⟨hs, Ioo_subset_Icc_self hc⟩, fun i j ne s hs c hc => phaseC_differ μ0 (q0 i) (q0 j) (w (s, c) ⟨hs, hc⟩) fun e => ne (diff e)⟩

variable [Fintype ι]

/-- Such states exist for every `κ`. -/
theorem there_are (hH : adjoint H = H) (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) (μ0 : 0 ≤ μ) (q0 : ∀ i, 0 < q i) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) (T0 : 0 ≤ T) (Tr : T < r) (small : μ ^ 2 * r < c₀)
    (ξc : ∀ i, Continuous (ξ₂ i)) (d : ∀ i n, HasDerivAt (ξ i) (ξ₁ i n) n) (d₁ : ∀ i n, HasDerivAt (ξ₁ i) (ξ₂ i n) n) (κ : ℝ) :
    ∃ Ψ G : ℝ → ℝ → W, Timeless κ (total κ (dust μ r) (rest r H)) T c₀ c₁ Ψ G ∧ (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, Heavyroad.wave κ (phase μ (q i) r) (told μ (q i) r U (ξ i)) s c₀) ∧
      ∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, Heavyroad.wave κ (phase μ (q i) r) (told μ (q i) r U (ξ i)) 0 c := by
  choose σsc χs χc χsc o _ _ using fun i => ride (T := T) (c₁ := c₁) μ0 (q0 i) c0 Tr small Ut (ξc i) (d i) (d₁ i)
  exact Mixedanswers.there_are T0 c01 (dust_filling hH μ0 c0 Tr small c₁) o κ

/-- **A state without time whose edges are a sum of quick waves is a mixture of insides filled with matter, and in each of them a body shows the proper time of relativity.** The edges of the state are a sum of quick waves, with the numbers `q i` and the amplitudes `ξ i`. Ask any question `A` about the body, together with any ranges of the two sizes of space. The answer is the sum of the answers in the single waves. In the wave `i` the body is in the state `U τ (ξ i n)`, where `τ` is the proper time of relativity since the sphere had its largest size, at these sizes, and `n` is the mass. The factor `thick ^ 2` is the density of the paths. The error is at most `C ‖A‖ / κ`. -/
theorem mixed_clocks (hH : adjoint H = H) (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) (μ0 : 0 ≤ μ) (q0 : ∀ i, 0 < q i) (diff : Function.Injective q) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) (T0 : 0 < T) (Tr : T < r) (small : μ ^ 2 * r < c₀)
    (ξc : ∀ i, Continuous (ξ₂ i)) (d : ∀ i n, HasDerivAt (ξ i) (ξ₁ i n) n) (d₁ : ∀ i n, HasDerivAt (ξ₁ i) (ξ₂ i n) n) :
    ∃ C κ₀ : ℝ, 0 ≤ C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ (total κ (dust μ r) (rest r H)) T c₀ c₁ Ψ G →
      (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, Heavyroad.wave κ (phase μ (q i) r) (told μ (q i) r U (ξ i)) s c₀) → (∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, Heavyroad.wave κ (phase μ (q i) r) (told μ (q i) r U (ξ i)) 0 c) →
      ∀ A : W →L[ℂ] W, ∀ s₀ s₁ u v, 0 ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ T → c₀ ≤ u → u ≤ v → v ≤ c₁ →
        ‖(∫ s in s₀..s₁, ∫ c in u..v, ⟪Ψ s c, A (Ψ s c)⟫_ℂ) -
          ∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ((thick μ (q i) r s c ^ 2 : ℝ) : ℂ) * ⟪U (since μ (q i) r s c) (ξ i (mass μ (q i) r s c)), A (U (since μ (q i) r s c) (ξ i (mass μ (q i) r s c)))⟫_ℂ‖ ≤ C * ‖A‖ / κ := by
  obtain ⟨σsc, σcc, χs, χc, χsc, g⟩ := dust_family (T := T) (c₁ := c₁) Ut μ0 q0 diff c0 Tr small ξc d d₁
  obtain ⟨C, κ₀, C0, k1, all⟩ := Mixedanswers.exact_edges T0 c01 (room μ0 c0 Tr small).1 (dust_filling hH μ0 c0 Tr small c₁) g
  refine ⟨C, κ₀, C0, k1, fun κ hκ Ψ G so e1 e2 A s₀ s₁ u v h0 h1 h2 j0 j1 j2 => ?_⟩
  have k := (all κ hκ Ψ G so e1 e2).2 A s₀ s₁ u v h0 h1 h2 j0 j1 j2
  have e : ∀ i s c, ⟪told μ (q i) r U (ξ i) s c, A (told μ (q i) r U (ξ i) s c)⟫_ℂ = ((thick μ (q i) r s c ^ 2 : ℝ) : ℂ) * ⟪U (since μ (q i) r s c) (ξ i (mass μ (q i) r s c)), A (U (since μ (q i) r s c) (ξ i (mass μ (q i) r s c)))⟫_ℂ := fun i s c => by
    rw [told, ← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
    push_cast
    ring
  simpa only [e] using k

#print axioms phaseC_differ
#print axioms dust_filling
#print axioms dust_family
#print axioms there_are
#print axioms mixed_clocks
end Mixeddust
