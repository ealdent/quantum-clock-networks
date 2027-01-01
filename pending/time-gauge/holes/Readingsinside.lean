import Sharpinside
import Exactsteps

/- **Two questions one after the other inside a black hole, exactly.**

`Exactsteps` has this for a universe with one size. Here it is for the inside of a black hole that does not turn, with its two sizes: the radius `r - s`, and `c`, the length squared times the radius. The equation without time is `Anyinside.Timeless`.

**What is proved.** `readings_inside`. A clock, any matter `Z` and two memories lie at rest in the tube. The clock sets off steps of the matter, and writes the answers to two questions into the memories, at the steps `i₁ < i₂`. All this is one energy that does not change, times the factor `√((r - s) / c)` that relativity gives to everything at rest. On the two edges the values are stories of all steps, with blank memories. Then exactly one state has these values, and at every radius and every length of the tube the memories show what quantum theory says for two questions in this order, if one asks once, under the condition of a later mark of the clock. Nothing is approximated, and the hole need not be large. At each pair of sizes the state is a history of all steps, in the sense of Feynman and Kitaev, with a matter `z s c` that obeys the equation of the empty inside. So the two sizes and the content do not act on each other in it.

**What this does not show.** That the energy of clock and matter together is zero is a condition on the edges. The clock shows all marks equally at every radius, so the steps are not tied to the fall of the radius. The energy is made for the steps. The clock is ideal, and the memories are put in. The equation has only the two sizes, and near the centre it is not expected to hold. -/
namespace Readingsinside
open scoped InnerProductSpace
open Set Clockbeside Clockinside Anyinside Evenclock Clockacts Twomemories Exactsteps Sharpinside
open Heavyinside (rest)
open Timeinside (bend bend_eq)
universe u₀
variable {Z : Type u₀} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z] {q p u v : ℕ} {σ : ℝ}

omit [CompleteSpace Z] in
/-- **A content without energy gives a state with any energy that vanishes on it.** If `T` takes every `w` to something on which the energy `H` is zero, then `T` takes a state of the empty inside to a state with the energy `H` at rest in the tube. -/
theorem filled {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (T : Z →L[ℂ] W) {H : W →L[ℂ] W} (still : ∀ w, H (T w) = 0) {κ r T₀ c₀ c₁ : ℝ} {y g : ℝ → ℝ → Z} (so : Timeless κ (fun _ _ => 0) T₀ c₀ c₁ y g) : Timeless κ (rest r H) T₀ c₀ c₁ (fun s c => T (y s c)) fun s c => T (g s c) where
  whole := T.continuous.comp so.whole
  whole' := T.continuous.comp so.whole'
  along s hs c hc := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt c (so.along s hs c hc)
  inward s hs c hc := by
    refine ((T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (so.inward s hs c hc)).congr_deriv ?_
    show T _ = -((κ : ℂ) • ((κ : ℂ) • T (y s c) - √((r - s) / c) • H (T (y s c))))
    rw [still, smul_zero, ContinuousLinearMap.zero_apply, sub_zero, sub_zero, map_neg, map_smul, map_smul]

/-- **Two questions one after the other inside a black hole, exactly.** On the edges `c = c₀` and `s = 0` the matter is `z₀ s` and `z₁ c`, with blank memories, in a story of all steps. Then exactly one state has these values. At every radius `r - s > 0` and every `c ≥ c₀` the state is a story with a matter `z s c`, and `z` is the state of the empty inside with the same edges. With the number `q p` of the marks the following holds at each mark `i σ`:
1. before the step `i₁` both memories are blank;
2. from `i₁` until `i₂` the first one shows `a` with the weight of `P₁ a` after the steps up to `i₁`;
3. from `i₂` on they show `a` and `b` with the weight of `P₂ b` after the steps from `i₁` to `i₂` after `P₁ a` after the steps up to `i₁`. -/
theorem readings_inside (q0 : 0 < q) (p0 : 0 < p) (σ0 : 0 < σ) (U : ℤ → Z ≃ₗᵢ[ℂ] Z) {P₁ : Fin u → Z →L[ℂ] Z} {P₂ : Fin v → Z →L[ℂ] Z} (hP₁ : Question P₁) (hP₂ : Question P₂) {i₁ i₂ : ℤ} (pos : 0 < i₁) (later : i₁ < i₂) (κ r : ℝ) {c₀ : ℝ} (c0 : 0 < c₀) {z₀ z₁ : ℝ → Z} (k₀ : Continuous z₀) (k₁ : Continuous z₁) :
    ∃ Ψ G, (∀ T c₁, Timeless κ (rest r (energy q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)))) T c₀ c₁ Ψ G) ∧
      (∀ s, Ψ s c₀ = story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z (z₀ s))) ∧ (∀ c, G 0 c = story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z (z₁ c))) ∧
      (∀ T < r, ∀ c₁ Ψ' G', Timeless κ (rest r (energy q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)))) T c₀ c₁ Ψ' G' → (∀ s ∈ Icc 0 T, Ψ' s c₀ = Ψ s c₀) → (∀ c ∈ Icc c₀ c₁, G' 0 c = G 0 c) → ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, Ψ' s c = Ψ s c) ∧
      ∃ z g : ℝ → ℝ → Z, (∀ T c₁, Timeless κ (fun _ _ => 0) T c₀ c₁ z g) ∧ (∀ s, z s c₀ = z₀ s) ∧ (∀ c, g 0 c = z₁ c) ∧
        ∀ s c, Ψ s c = story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z (z s c)) ∧ ‖Ψ s c‖ = ‖z s c‖ ∧ ∀ i : ℤ, 2 * |i| < q →
        (i < i₁ → ((q * p : ℕ) : ℝ) * ‖hand (Kept u v Z) (q * p) (rate q σ) (i * σ) (Ψ s c) (0, 0)‖ ^ 2 = ‖z s c‖ ^ 2) ∧
        (i₁ ≤ i → i < i₂ → ∀ a : Fin u, ((q * p : ℕ) : ℝ) * ‖hand (Kept u v Z) (q * p) (rate q σ) (i * σ) (Ψ s c) (a.succ, 0)‖ ^ 2 = ‖P₁ a (done U i₁ (z s c))‖ ^ 2) ∧
        (i₂ ≤ i → ∀ (a : Fin u) (b : Fin v), ((q * p : ℕ) : ℝ) * ‖hand (Kept u v Z) (q * p) (rate q σ) (i * σ) (Ψ s c) (a.succ, b.succ)‖ ^ 2 = ‖P₂ b (between U i₁ i₂ (P₁ a (done U i₁ (z s c))))‖ ^ 2) := by
  have told := fun (w : Z) (i : ℤ) (hi : 2 * |i| < q) => story_reads q0 p0 σ0 U hP₁ hP₂ pos later w hi
  have len : ∀ w : Z, ‖story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z w)‖ = ‖w‖ := fun w => by rw [story_norm, blank_norm]
  obtain ⟨H, hH⟩ : ∃ H, H = energy q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Z →L[ℂ] Both (q * p) (Kept u v Z), ∀ w, T w = story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) (blank u v Z w) := ⟨story q0 p0 σ0 (done (recording U hP₁ hP₂ i₁ i₂)) ∘L blank u v Z, fun _ => rfl⟩
  have still : ∀ w, H (T w) = 0 := fun w => by rw [hH, hT, story_zero]
  obtain ⟨z, g, wv⟩ := Twoedges.there_is (V := fun _ _ => (κ : ℂ) • ((κ : ℂ) • (1 : Z →L[ℂ] Z) - 0)) continuous_const c₀ k₀ k₁
  have so : ∀ T₀ c₁, Timeless κ (fun _ _ => (0 : Z →L[ℂ] Z)) T₀ c₀ c₁ z g := fun T₀ c₁ => ⟨wv.whole, wv.slope, fun s _ c _ => wv.along s c, fun s _ c _ => wv.inward s c⟩
  rw [← hH]
  simp only [← hT] at told len ⊢
  refine ⟨_, _, fun T₀ c₁ => filled T still (so T₀ c₁), fun s => congrArg T (wv.first s), fun c => congrArg T (wv.second c), fun T₀ _ c₁ Ψ' G' so' e' f' => ?_, z, g, so, wv.first, wv.second, fun s c => ⟨rfl, len (z s c), told (z s c)⟩⟩
  have cH : ContinuousOn (fun p : ℝ × ℝ => rest r H p.1 p.2) (Icc 0 T₀ ×ˢ Icc c₀ c₁) := (rest_cont r H c0).continuousOn.congr fun p hp => by
    show rest r _ p.1 p.2 = rest r _ p.1 (bend c₀ p.2)
    rw [bend_eq hp.2.1]
  have cV : ContinuousOn (fun x : ℝ × ℝ => (κ : ℂ) • ((κ : ℂ) • (1 : Both (q * p) (Kept u v Z) →L[ℂ] Both (q * p) (Kept u v Z)) - rest r H x.1 x.2)) (Icc 0 T₀ ×ˢ Icc c₀ c₁) := (continuousOn_const.sub cH).const_smul (κ : ℂ)
  have one : ∀ s c w, rest r H s c ((ContinuousLinearMap.id ℂ _) w) = (ContinuousLinearMap.id ℂ _) (rest r H s c w) := fun _ _ _ => rfl
  exact fun s hs c hc => (Twoedges.only_one cV (seen _ one so' e' f') (seen _ one (filled T still (so T₀ c₁)) (fun _ _ => rfl) fun _ _ => rfl) s hs c hc).1

#print axioms filled
#print axioms readings_inside
end Readingsinside
