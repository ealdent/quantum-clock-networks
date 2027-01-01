import Sharptotal
import Heavyinside

/- **Inside a black hole a clock tells the time exactly, if the energy of clock and rest together is sharp.**

`Sharptotal` has this law for a universe with one size. Here it is shown for the inside of a black hole that does not turn. Space is a tube there, with a length and a radius. The radius is `r - s`, and `c` is the length squared times the radius. The equation without time is `∂_s ∂_c Ψ = - κ (κ - h) Ψ` (`Anyinside.Timeless`), where `h s c` is the energy of the content. A state is fixed by its values on two edges: at the first length number `c = c₀`, and at the first radius `s = 0` (`Twoedges`).

**What is proved.**
1. `stays_sharp`: if the values on both edges have a sharp energy `E` of clock and rest together, then the state has it at all sizes of the tube. The energy `h s c` may be anything that does not mix different energies of clock and rest. A clock and a rest that both lie at rest in the tube are an example: there `h s c = √((r - s) / c) (clock + rest)`.
2. `inside_exact`: for all such values on the edges there is exactly one state. In it the rest obeys Schrödinger's equation in the reading of the clock, at every radius `0 < r - s ≤ r` and every length, for every `κ`. All marks of the clock have the same weight at each pair of sizes.

Nothing is approximated. No history and no packet is used, the black hole need not be large, and the energy `E` may be so large that it bends the tube. The law holds as near to the centre as one likes, in this equation.

**What this does not show.** That the energy is sharp on the edges is a condition. The time is one between clock and rest. It does not say how large the tube is, and so nothing about the age of the inside. The equation has only the two sizes, everything is even along the tube, and near the centre this equation is not expected to hold. Clock and rest do not act on each other. -/
namespace Sharpinside
open scoped InnerProductSpace
open MeasureTheory Set Function Clockbeside Clockinside Anyinside Sharptotal
open Heavyinside (rest)
open Timeinside (bend bend_eq bend_pos)

section state
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {κ T c₀ c₁ : ℝ} {h : ℝ → ℝ → W →L[ℂ] W} {Ψ G : ℝ → ℝ → W}

omit [CompleteSpace W] in
/-- A state, seen through a question `A` that commutes with the energy of the content, has the values that `A` makes of the edges. -/
theorem seen (A : W →L[ℂ] W) (comm : ∀ s c w, h s c (A w) = A (h s c w)) (so : Timeless κ h T c₀ c₁ Ψ G) {f v : ℝ → W} (hf : ∀ s ∈ Icc 0 T, A (Ψ s c₀) = f s) (hv : ∀ c ∈ Icc c₀ c₁, A (G 0 c) = v c) :
    Twoedges.WaveOn (fun s c => (κ : ℂ) • ((κ : ℂ) • (1 : W →L[ℂ] W) - h s c)) T c₀ c₁ f v (fun s c => A (Ψ s c)) fun s c => A (G s c) where
  whole := (A.continuous.comp so.whole).continuousOn
  slope := (A.continuous.comp so.whole').continuousOn
  along s hs c hc := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt c (so.along s hs c hc)
  inward s hs c hc := by
    refine ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (so.inward s hs c hc)).congr_deriv ?_
    show A _ = -((κ : ℂ) • ((κ : ℂ) • A (Ψ s c) - h s c (A (Ψ s c))))
    rw [map_neg, map_smul, map_sub, map_smul, comm]
  first := hf
  second := hv

/-- **A sharp energy stays sharp at all sizes of the tube.** -/
theorem stays_sharp (ch : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)) {H : W →L[ℂ] W} (comm : ∀ s c w, h s c (H w) = H (h s c w)) {E : ℂ} (so : Timeless κ h T c₀ c₁ Ψ G)
    (edge : ∀ s ∈ Icc 0 T, H (Ψ s c₀) = E • Ψ s c₀) (first : ∀ c ∈ Icc c₀ c₁, H (G 0 c) = E • G 0 c) : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, H (Ψ s c) = E • Ψ s c := by
  let A : W →L[ℂ] W := H - E • ContinuousLinearMap.id ℂ W
  have hA : ∀ w, A w = H w - E • w := fun _ => rfl
  have cA : ∀ s c w, h s c (A w) = A (h s c w) := fun s c w => by rw [hA, hA, map_sub, comm, map_smul]
  have cV : ContinuousOn (fun p : ℝ × ℝ => (κ : ℂ) • ((κ : ℂ) • (1 : W →L[ℂ] W) - h p.1 p.2)) (Icc 0 T ×ˢ Icc c₀ c₁) := (continuousOn_const.sub ch).const_smul (κ : ℂ)
  have a := seen (f := fun _ => 0) (v := fun _ => 0) A cA so (fun s hs => by rw [hA, edge s hs, sub_self]) fun c hc => by rw [hA, first c hc, sub_self]
  have o := seen (f := fun _ => 0) (v := fun _ => 0) (0 : W →L[ℂ] W) (fun s c w => by simp) so (fun _ _ => rfl) fun _ _ => rfl
  intro s hs c hc
  have z := (Twoedges.only_one cV a o s hs c hc).1
  exact sub_eq_zero.mp ((hA _).symm.trans z)
end state

section clock
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {m : ℕ} {ω E : ℝ} {g : Y →L[ℂ] Y}

/-- The energy of a content at rest in the tube is continuous where the length is not zero. -/
theorem rest_cont {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (r : ℝ) (H : W →L[ℂ] W) {c₀ : ℝ} (c0 : 0 < c₀) : Continuous fun p : ℝ × ℝ => rest r H p.1 (bend c₀ p.2) := by
  have b : Continuous fun p : ℝ × ℝ => bend c₀ p.2 := by unfold bend; fun_prop
  have q : Continuous fun p : ℝ × ℝ => √((r - p.1) / bend c₀ p.2) := Real.continuous_sqrt.comp ((continuous_const.sub continuous_fst).div b fun p => (bend_pos c0 p.2).ne')
  exact q.smul continuous_const

/-- **Inside a black hole the clock tells the time exactly.** A clock and a rest lie at rest in the tube and do not act on each other. On the two edges the values are given, continuous and with a sharp energy `E` of clock and rest together. Then exactly one state has these values. At every radius `r - s` and every length, every question `B` about the rest gets at the mark `b + u` the answer that the rest at the mark `b` gives after it has moved by its own energy for the time `u`, and all marks have the same weight. -/
theorem inside_exact (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (κ r : ℝ) {c₀ : ℝ} (c0 : 0 < c₀) {f v : ℝ → Both m Y} (cf : Continuous f) (cv : Continuous v) (sf : ∀ s, joint m g ω (f s) = (E : ℂ) • f s) (sv : ∀ c, joint m g ω (v c) = (E : ℂ) • v c) :
    ∃ Ψ G, (∀ T c₁, Timeless κ (rest r (joint m g ω)) T c₀ c₁ Ψ G) ∧ (∀ s, Ψ s c₀ = f s) ∧ (∀ c, G 0 c = v c) ∧
      (∀ T < r, ∀ c₁ Ψ' G', Timeless κ (rest r (joint m g ω)) T c₀ c₁ Ψ' G' → (∀ s ∈ Icc 0 T, Ψ' s c₀ = f s) → (∀ c ∈ Icc c₀ c₁, G' 0 c = v c) → ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, Ψ' s c = Ψ s c) ∧
      ∀ s, 0 ≤ s → s < r → ∀ c, c₀ ≤ c → ∀ b, m * ‖hand Y m ω b (Ψ s c)‖ ^ 2 = ‖Ψ s c‖ ^ 2 ∧ ∀ u (B : Y →L[ℂ] Y),
        ⟪hand Y m ω (b + u) (Ψ s c), B (hand Y m ω (b + u) (Ψ s c))⟫_ℂ = ⟪(own g self).go u (hand Y m ω b (Ψ s c)), B ((own g self).go u (hand Y m ω b (Ψ s c)))⟫_ℂ := by
  have Hc := rest_cont r (joint m g ω) c0
  have Vc : Continuous fun p : ℝ × ℝ => (κ : ℂ) • ((κ : ℂ) • (1 : Both m Y →L[ℂ] Both m Y) - rest r (joint m g ω) p.1 (bend c₀ p.2)) := (continuous_const.sub Hc).const_smul (κ : ℂ)
  obtain ⟨Ψ, G, wv⟩ := Twoedges.there_is (V := fun s c => (κ : ℂ) • ((κ : ℂ) • (1 : Both m Y →L[ℂ] Both m Y) - rest r (joint m g ω) s (bend c₀ c))) Vc c₀ cf cv
  have so : ∀ T c₁, Timeless κ (rest r (joint m g ω)) T c₀ c₁ Ψ G := fun T c₁ => ⟨wv.whole, wv.slope, fun s _ c _ => wv.along s c, fun s _ c hc => (wv.inward s c).congr_deriv (by rw [bend_eq hc.1.le]; rfl)⟩
  have ch : ∀ T c₁, ContinuousOn (fun p : ℝ × ℝ => rest r (joint m g ω) p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁) := fun T c₁ => Hc.continuousOn.congr fun p hp => by
    show rest r _ p.1 p.2 = rest r _ p.1 (bend c₀ p.2)
    rw [bend_eq hp.2.1]
  have comm : ∀ s c w, rest r (joint m g ω) s c (joint m g ω w) = joint m g ω (rest r (joint m g ω) s c w) := fun s c w => by
    show √((r - s) / c) • joint m g ω (joint m g ω w) = joint m g ω (√((r - s) / c) • joint m g ω w)
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  refine ⟨Ψ, G, so, wv.first, wv.second, fun T _ c₁ Ψ' G' so' e' f' s hs c hc => ?_, fun s s0 _ c hc b => ?_⟩
  · have cV : ContinuousOn (fun p : ℝ × ℝ => (κ : ℂ) • ((κ : ℂ) • (1 : Both m Y →L[ℂ] Both m Y) - rest r (joint m g ω) p.1 p.2)) (Icc 0 T ×ˢ Icc c₀ c₁) := (continuousOn_const.sub (ch T c₁)).const_smul (κ : ℂ)
    have one : ∀ s c w, rest r (joint m g ω) s c ((ContinuousLinearMap.id ℂ (Both m Y)) w) = (ContinuousLinearMap.id ℂ (Both m Y)) (rest r (joint m g ω) s c w) := fun _ _ _ => rfl
    exact (Twoedges.only_one cV (seen _ one so' e' f') (seen _ one (so T c₁) (fun s _ => wv.first s) fun c _ => wv.second c) s hs c hc).1
  · have e := stays_sharp (ch s c) comm (so s c) (fun t _ => by rw [wv.first]; exact sf t) (fun d _ => by rw [wv.second]; exact sv d) s ⟨s0, le_rfl⟩ c ⟨hc, le_rfl⟩
    exact ⟨all_equal m0 ω0 self e b, fun u B => exact_answer m0 ω0 self e b u B⟩
end clock

#print axioms seen
#print axioms stays_sharp
#print axioms rest_cont
#print axioms inside_exact
end Sharpinside
