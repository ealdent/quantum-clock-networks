import Mixedanswers

/- **Inside of a black hole a state without time whose edges are a sum of quick waves is a mixture of black holes, in each of which the content follows Schrödinger's equation.**

Here `Mixedanswers` is applied to any content that does not change the path of the black hole. Its energy `h s c` may depend on both sizes of space, `b = r - s` and `c = a ^ 2 * b > 0`, and its levels may pass into each other (`Within`).

**The states.** Choose finitely many different units of length `q i` along the tube, and for each of them any smooth family `ξ i n` of states of the content, one for each path `c = n + q i ^ 2 * s`. The unit `q` and the number `n` fix the mass of a black hole by `2 m = r + n / q ^ 2`. For `n ≥ c₀` the path begins at the first size of the sphere, and for `n < c₀` it enters through the edge `c = c₀`. So `ξ` sets the values of the state on both edges, and nothing else is asked.

**What is proved** (`inside`). Each `ξ i` begins a story `φ i` that follows Schrödinger's equation along its black holes. Every state without time with these edges is the sum of the waves of these stories, with a mean square error of at most `C / κ ^ 2`. Ask any question `A` about the content, together with any ranges of the two sizes. The answer is the sum of the answers in the single stories, up to `C ‖A‖ / κ`. Such states exist for every `κ` (`there_are`).

So the stories are not put into the question. They are in the values of the state on its edges. `Askedyes` shows a mixture for every state, without quick waves on the edges. Questions that are as fine as `1 / κ` are treated in `Finely`. In one state there are as many times as units `q`: at the same sizes of space the content has another age in each story.

What this does not show. What `Mixedanswers` and `Anyinside` list. -/
namespace Mixedinside
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Timeinside Heavyroad Mixedholes Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- A story of a light content is a story in the sense of `Heavyroad`, with no mean energy. -/
theorem as_ride {q : ℝ} (q0 : q ≠ 0) {h : ℝ → ℝ → W →L[ℂ] W} {φ φc φs φcs : ℝ → ℝ → W} (co : Course q h φ φc φs φcs) (T c₀ c₁ : ℝ) :
    Ride (fun _ _ => 0) h T c₀ c₁ (fun s c => c / q + q * s) (fun _ _ => q) (fun _ _ => 1 / q) (fun _ _ => 0) φ φs φc φcs where
  c_σ := (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 / q + q * p.1).continuousOn
  c_σs := continuousOn_const
  c_σc := continuousOn_const
  c_σsc := continuousOn_const
  c_χ := co.whole.continuousOn
  c_χs := co.wholes.continuousOn
  c_χc := co.wholec.continuousOn
  c_χsc := co.wholecs.continuousOn
  σ_s := fun s _ c _ => by simpa using ((hasDerivAt_id s).const_mul q).const_add (c / q)
  σ_c := fun s _ c _ => ((hasDerivAt_id c).div_const q).add_const (q * s)
  σ_sc := fun s _ c _ => hasDerivAt_const c q
  χ_s := fun s _ c _ => co.ins s c
  χ_c := fun s _ c _ => co.inc s c
  χ_sc := fun s _ c _ => mixed co.wholecs co.wholec co.inc co.ins co.incs s c
  road := fun s _ c _ => by field_simp; ring
  law := fun s _ c _ => by
    have l := congrArg (fun x : W => (1 / q) • x) (co.law s c)
    simp only [smul_add, smul_neg, smul_smul] at l
    rw [zero_smul, add_zero]
    have a : 1 / q * q ^ 2 = q := by field_simp
    have b : (1 / q) • Complex.I • q • h s c (φ s c) = Complex.I • h s c (φ s c) := by
      rw [smul_comm (1 / q) Complex.I, smul_smul, one_div_mul_cancel q0, one_smul]
    rw [a] at l
    rw [l, b]

omit [CompleteSpace W] in
theorem no_mean (κ : ℝ) (h : ℝ → ℝ → W →L[ℂ] W) : total κ (fun _ _ => 0) h = h := by
  funext s c
  rw [total, mul_zero, zero_smul, zero_add]

/-- The content on the rectangle. -/
theorem filling {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (w : Timeinside.Within h h₁ h₂) {c₀ : ℝ} (c0 : 0 < c₀) (T c₁ : ℝ) :
    Filling (fun _ _ => 0) (fun _ _ => 0) (fun s c => h s (bend c₀ c)) (fun s c => bend₁ c₀ c • h₁ s (bend c₀ c)) T c₀ c₁ 1 where
  c_e := continuousOn_const
  c_e' := continuousOn_const
  c_h := (w.content c0).1.continuousOn
  c_h' := (w.content c0).2.1.continuousOn
  e_c := fun _ _ c _ => hasDerivAt_const c 0
  h_c := fun s _ c _ => (w.content c0).2.2.2.1 s c
  self := fun s _ c _ => w.self s _ (bend_pos c0 c)
  room := fun _ _ _ _ => by norm_num

variable {ι : Type*} [Fintype ι]

/-- **Inside of a black hole a state without time whose edges are a sum of quick waves is a mixture of black holes, in each of which the content follows Schrödinger's equation.** The edges of the state are a sum of quick waves with the units `q i` and with the amplitudes `ξ i` that change slowly. Each `ξ i` begins a story `φ i`, which follows Schrödinger's equation along the black holes of the unit `q i` and keeps its length. Then the state is the sum of the waves of these stories on the whole rectangle, and every question about the content is answered as in a mixture of the stories. `C` depends neither on `κ` nor on the question nor on the ranges of sizes. -/
theorem inside {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (w : Timeinside.Within h h₁ h₂) {T c₀ c₁ : ℝ} (T0 : 0 < T) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) {q : ι → ℝ} (q0 : ∀ i, q i ≠ 0) (diff : Function.Injective q)
    {ξ ξ₁ ξ₂ : ι → ℝ → W} (ξc : ∀ i, Continuous (ξ₂ i)) (dξ : ∀ i c, HasDerivAt (ξ i) (ξ₁ i c) c) (dξ₁ : ∀ i c, HasDerivAt (ξ₁ i) (ξ₂ i c) c) :
    ∃ φ : ι → ℝ → ℝ → W, (∀ i c, φ i 0 c = ξ i c) ∧
      (∀ i n s, c₀ ≤ n + q i ^ 2 * s → HasDerivAt (fun s => φ i s (n + q i ^ 2 * s)) (-(Complex.I • q i • h s (n + q i ^ 2 * s) (φ i s (n + q i ^ 2 * s)))) s) ∧
      (∀ i n s, ‖φ i s (n + q i ^ 2 * s)‖ = ‖ξ i n‖) ∧
      (∀ κ : ℝ, ∃ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G ∧ (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, tale κ (q i) (φ i) s c₀) ∧ ∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, tale κ (q i) (fun _ c => ξ i c) 0 c) ∧
      ∃ C κ₀ : ℝ, 0 ≤ C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G →
        (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, tale κ (q i) (φ i) s c₀) → (∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, tale κ (q i) (fun _ c => ξ i c) 0 c) →
        (∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - ∑ i, tale κ (q i) (φ i) s c‖ ^ 2 ≤ C / κ ^ 2) ∧
        ∀ A : W →L[ℂ] W, ∀ s₀ s₁ u v, 0 ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ T → c₀ ≤ u → u ≤ v → v ≤ c₁ →
          ‖(∫ s in s₀..s₁, ∫ c in u..v, ⟪Ψ s c, A (Ψ s c)⟫_ℂ) - ∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ⟪φ i s c, A (φ i s c)⟫_ℂ‖ ≤ C * ‖A‖ / κ := by
  choose φ φc φs φcs co start law len using fun i => courses w c0 (q0 i) (ξc i) (dξ i) (dξ₁ i)
  have same : ∀ κ Ψ G, Timeless κ (total κ (fun _ _ => 0) fun s c => h s (bend c₀ c)) T c₀ c₁ Ψ G ↔ Timeless κ h T c₀ c₁ Ψ G := fun κ Ψ G => by
    rw [no_mean]
    constructor
    · intro so
      exact ⟨so.whole, so.whole', so.along, fun s hs c hc => (so.inward s hs c hc).congr_deriv (by rw [bend_eq hc.1.le])⟩
    · intro so
      exact ⟨so.whole, so.whole', so.along, fun s hs c hc => (so.inward s hs c hc).congr_deriv (by rw [bend_eq hc.1.le])⟩
  have rides := fun i => as_ride (q0 i) (co i) T c₀ c₁
  have g : Family (fun _ _ => 0) (fun s c => h s (bend c₀ c)) T c₀ c₁ (fun i s c => c / q i + q i * s) (fun i _ _ => q i) (fun i _ _ => 1 / q i) (fun _ _ _ => 0) (fun _ _ _ => 0) φ φs φc φcs :=
    ⟨rides, fun _ => continuousOn_const, fun i _ _ c _ => hasDerivAt_const c _, fun i j ne s _ c _ e => ne (diff (by
      have := congrArg (fun x : ℝ => x⁻¹) e
      simpa using this))⟩
  have first : ∀ κ c, ∑ i, tale κ (q i) (fun _ c => ξ i c) 0 c = ∑ i, tale κ (q i) (φ i) 0 c := fun κ c => Finset.sum_congr rfl fun i _ => by
    simp only [tale, start]
  refine ⟨φ, start, law, len, fun κ => ?_, ?_⟩
  · obtain ⟨Ψ, G, so, e1, e2⟩ := Mixedanswers.there_are T0.le c01 (filling w c0 T c₁) rides κ
    exact ⟨Ψ, G, (same κ Ψ G).mp so, e1, fun c hc => (e2 c hc).trans (first κ c).symm⟩
  · obtain ⟨C, κ₀, C0, k1, all⟩ := Mixedanswers.exact_edges T0 c01 one_pos (filling w c0 T c₁) g
    exact ⟨C, κ₀, C0, k1, fun κ hκ Ψ G so e1 e2 => all κ hκ Ψ G ((same κ Ψ G).mpr so) e1 fun c hc => (e2 c hc).trans (first κ c)⟩

#print axioms as_ride
#print axioms no_mean
#print axioms filling
#print axioms inside
end Mixedinside
