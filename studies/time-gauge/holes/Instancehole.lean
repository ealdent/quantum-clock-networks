import Sharpinside

/- **One state inside a black hole in which the rest changes with the mark of the clock.**

`Sharpinside.inside_exact` asks that the values on the two edges have a sharp energy of clock and rest together. This file writes down such values that are not zero, for a rest with two energies `0` and `ω`, and follows the state into the hole.

**What is proved.**
* `scaled`: if `w` has the sharp energy `E`, and the number `ψ s c` obeys the equation `∂_s ∂_c ψ = - κ (κ - √((r - s) / c) E) ψ`, then `ψ s c • w` is a state of the inside.
* `hole_changes`: take `w` from `Sharptotal.two_change`, the value `w` on the edge `c = c₀` and the slope `0` on the edge `s = 0`. The one state with these edges is `ψ s c • w` with a number `ψ` that is `1` on both edges and continuous. At every pair of sizes the answer to the question `e₀ + e₁` is `ψ s c` times its largest value at the mark `0`, and it is zero at the mark `π / ω`. For each `s` the number `ψ s c` is not zero for `c` near `c₀`.
* `two_levels`: a rest with two states and the energies `0` and `1` exists, so the hypotheses of `hole_changes` are met.

**What this does not show.** It is not shown that `ψ s c` is not zero away from the edges. Where it is zero the state is zero and every answer is zero. If the factor in the equation were a constant `V > 0`, the solution with these edges would be the Bessel function `J₀ (2 √(V s (c - c₀)))`, which has zeros; this is not proved here. The change with the mark is the one of `Sharptotal.two_change`: the hole only multiplies it by `ψ s c`. -/
namespace Instancehole
open scoped InnerProductSpace
open Set Clockbeside Clockinside Anyinside Sharptotal Sharpinside
open Heavyinside (rest)
open Timeinside (bend bend_eq bend_pos)

/-- The number in the equation for a state with the sharp energy `E`. -/
noncomputable def pull (κ r c₀ E s c : ℝ) : ℂ →L[ℂ] ℂ := ((κ * (κ - √((r - s) / bend c₀ c) * E) : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)

theorem pull_cont (κ r E : ℝ) {c₀ : ℝ} (c0 : 0 < c₀) : Continuous fun p : ℝ × ℝ => pull κ r c₀ E p.1 p.2 := by
  have b : Continuous fun p : ℝ × ℝ => bend c₀ p.2 := by unfold bend; fun_prop
  have q : Continuous fun p : ℝ × ℝ => √((r - p.1) / bend c₀ p.2) := Real.continuous_sqrt.comp ((continuous_const.sub continuous_fst).div b fun p => (bend_pos c0 p.2).ne')
  exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub (q.mul continuous_const)))).smul continuous_const

section clock
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {m : ℕ} {ω : ℝ} {g : Y →L[ℂ] Y}

omit [CompleteSpace Y] in
/-- **A state with a sharp energy, times a number that obeys the equation for this energy, is a state of the inside.** -/
theorem scaled {κ r c₀ E : ℝ} {w : Both m Y} (e : joint m g ω w = (E : ℂ) • w) {f v : ℝ → ℂ} {ψ u : ℝ → ℝ → ℂ} (wv : Twoedges.Wave (pull κ r c₀ E) c₀ f v ψ u) (T c₁ : ℝ) :
    Timeless κ (rest r (joint m g ω)) T c₀ c₁ (fun s c => ψ s c • w) fun s c => u s c • w where
  whole := wv.whole.smul continuous_const
  whole' := wv.slope.smul continuous_const
  along s _ c _ := (wv.along s c).smul_const w
  inward s _ c hc := by
    refine ((wv.inward s c).smul_const w).congr_deriv ?_
    show (-(pull κ r c₀ E s c (ψ s c))) • w = -((κ : ℂ) • ((κ : ℂ) • ψ s c • w - √((r - s) / c) • joint m g ω (ψ s c • w)))
    rw [map_smul, e, pull, bend_eq hc.1.le]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ← Complex.coe_smul, smul_smul, ← sub_smul, ← neg_smul, smul_eq_mul]
    congr 1
    push_cast
    ring

/-- **Inside the hole the rest goes from one answer to the opposite one.** The rest has two states `e₀`, `e₁` with the energies `0` and `ω`. There are a state `w ≠ 0` of clock and rest and a continuous number `ψ s c`, equal to `1` on both edges, so that `ψ s c • w` is the one state of the inside with the value `w` on the edge `c = c₀` and the slope `0` on the edge `s = 0`. At all sizes the answer to `e₀ + e₁` at the mark `0` is `ψ s c` times its largest value, and at the mark `π / ω` it is zero. For each `s` the number `ψ s c` is not zero for `c` near `c₀`. -/
theorem hole_changes (m2 : 2 ≤ m) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (κ r : ℝ) {c₀ : ℝ} (c0 : 0 < c₀) {e₀ e₁ : Y} (n₀ : ‖e₀‖ = 1) (n₁ : ‖e₁‖ = 1) (o : ⟪e₀, e₁⟫_ℂ = 0) (g₀ : g e₀ = 0) (g₁ : g e₁ = (ω : ℂ) • e₁) :
    ∃ (w : Both m Y) (ψ u : ℝ → ℝ → ℂ), w ≠ 0 ∧ joint m g ω w = (ω : ℂ) • w ∧ (Continuous fun p : ℝ × ℝ => ψ p.1 p.2) ∧ (∀ s, ψ s c₀ = 1) ∧ (∀ c, ψ 0 c = 1) ∧ (∀ c, u 0 c = 0) ∧
      (∀ T c₁, Timeless κ (rest r (joint m g ω)) T c₀ c₁ (fun s c => ψ s c • w) fun s c => u s c • w) ∧
      (∀ T < r, ∀ c₁ Ψ' G', Timeless κ (rest r (joint m g ω)) T c₀ c₁ Ψ' G' → (∀ s ∈ Icc 0 T, Ψ' s c₀ = w) → (∀ c ∈ Icc c₀ c₁, G' 0 c = 0) → ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, Ψ' s c = ψ s c • w) ∧
      (∀ s c, ⟪e₀ + e₁, hand Y m ω 0 (ψ s c • w)⟫_ℂ = ψ s c * (((1 / √m : ℝ) : ℂ) * 2) ∧ ⟪e₀ + e₁, hand Y m ω (Real.pi / ω) (ψ s c • w)⟫_ℂ = 0) ∧
      ∀ s, ∃ δ > 0, ∀ c, |c - c₀| < δ → ψ s c ≠ 0 := by
  obtain ⟨w, sharp, -, big, none⟩ := two_change (g := g) m2 ω0 n₀ n₁ o g₀ g₁
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have w0 : w ≠ 0 := fun h => by
    rw [h, map_zero, inner_zero_right] at big
    have : ((1 / √m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 / √(m : ℝ)) ≠ 0)
    exact absurd big.symm (mul_ne_zero this two_ne_zero)
  obtain ⟨ψ, u, wv⟩ := Twoedges.there_is (pull_cont κ r ω c0) c₀ (f := fun _ => (1 : ℂ)) (v := fun _ => (0 : ℂ)) continuous_const continuous_const
  have so := scaled (r := r) sharp wv
  have flat : ∀ c, ψ 0 c = 1 := fun c => by
    have d : ∀ x, HasDerivAt (ψ 0) 0 x := fun x => by simpa only [wv.second] using wv.along 0 x
    rw [is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) c c₀, wv.first]
  obtain ⟨Ψ₀, G₀, -, -, -, one, -⟩ := inside_exact (m := m) (ω := ω) (E := ω) (g := g) (by omega) ω0 self κ r c0 (f := fun _ => w) (v := fun _ => 0) continuous_const continuous_const (fun _ => sharp) fun _ => by simp
  refine ⟨w, ψ, u, w0, sharp, wv.whole, wv.first, flat, wv.second, so, fun T hT c₁ Ψ' G' so' e' f' s hs c hc => ?_, fun s c => ?_, fun s => ?_⟩
  · rw [one T hT c₁ Ψ' G' so' e' f' s hs c hc]
    refine (one T hT c₁ _ _ (so T c₁) (fun s _ => ?_) (fun c _ => ?_) s hs c hc).symm
    · show ψ s c₀ • w = w
      rw [wv.first, one_smul]
    · show u 0 c • w = 0
      rw [wv.second, zero_smul]
  · rw [map_smul, map_smul, inner_smul_right, inner_smul_right, big, none, mul_zero]
    exact ⟨rfl, rfl⟩
  · have cs : Continuous (ψ s) := wv.whole.comp (Continuous.prodMk_right s)
    have near : {c | ψ s c ≠ 0} ∈ nhds c₀ := (cs.isOpen_preimage _ isOpen_compl_singleton).mem_nhds (by show ψ s c₀ ≠ 0; rw [wv.first]; exact one_ne_zero)
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.mp near
    exact ⟨δ, δ0, fun c hc => hδ (by rwa [Metric.mem_ball, Real.dist_eq])⟩
end clock

/-! ### A rest with two energies -/

/-- The two states of the rest. -/
noncomputable def low : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

noncomputable def high : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- The energy of the rest: `0` in the state `low` and `1` in the state `high`. -/
noncomputable def lift : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (innerSL ℂ high).smulRight high

theorem lift_at (x : EuclideanSpace ℂ (Fin 2)) : lift x = ⟪high, x⟫_ℂ • high := rfl

/-- **The hypotheses of `hole_changes` are met** by a rest with two states, a clock with two levels and the step `ω = 1`. -/
theorem two_levels : ‖low‖ = 1 ∧ ‖high‖ = 1 ∧ ⟪low, high⟫_ℂ = 0 ∧ lift low = 0 ∧ lift high = ((1 : ℝ) : ℂ) • high ∧ ∀ x y, ⟪lift x, y⟫_ℂ = ⟪x, lift y⟫_ℂ := by
  refine ⟨by simp [low], by simp [high], by simp [low, high, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply], by simp [lift_at, low, high, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply], by simp [lift_at, high, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply], fun x y => ?_⟩
  rw [lift_at, lift_at, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- **The state of `hole_changes` exists** for this rest, in a hole of any radius `r`, for any `κ` and any first length number `c₀ > 0`. -/
theorem hole_instance (κ r : ℝ) {c₀ : ℝ} (c0 : 0 < c₀) : ∃ (w : Both 2 (EuclideanSpace ℂ (Fin 2))) (ψ u : ℝ → ℝ → ℂ), w ≠ 0 ∧ (∀ s, ψ s c₀ = 1) ∧ (∀ c, ψ 0 c = 1) ∧
    (∀ T c₁, Timeless κ (rest r (joint 2 lift 1)) T c₀ c₁ (fun s c => ψ s c • w) fun s c => u s c • w) ∧
    (∀ s c, ⟪low + high, hand _ 2 1 0 (ψ s c • w)⟫_ℂ = ψ s c * (((1 / √(2 : ℕ) : ℝ) : ℂ) * 2) ∧ ⟪low + high, hand _ 2 1 (Real.pi / 1) (ψ s c • w)⟫_ℂ = 0) ∧
    ∀ s, ∃ δ > 0, ∀ c, |c - c₀| < δ → ψ s c ≠ 0 := by
  obtain ⟨n₀, n₁, o, g₀, g₁, self⟩ := two_levels
  obtain ⟨w, ψ, u, w0, -, -, e₁, e₂, -, so, -, law, near⟩ := hole_changes (m := 2) le_rfl one_ne_zero self κ r c0 n₀ n₁ o g₀ g₁
  exact ⟨w, ψ, u, w0, e₁, e₂, so, law, near⟩

#print axioms pull_cont
#print axioms scaled
#print axioms hole_changes
#print axioms lift_at
#print axioms two_levels
#print axioms hole_instance
end Instancehole
