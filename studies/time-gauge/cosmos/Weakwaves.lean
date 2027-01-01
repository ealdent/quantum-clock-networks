import Anycontent

/- **In every state of a universe with weak waves of gravity, everything in it follows Schrödinger's equation.**

**The setting.** To the size of space we add waves of gravity. Each wave `j` has a strength `Γ j`, the momentum `P j` that belongs to it, and a wave number `n j`. To the lowest order relativity gives it the energy `(P² / a² + n² a² Γ²) / 2` for conformal time (`wavy`). For two lengths `a exp (± q / 2)` across the wave, the strength is `Γ = q √(K / 24)`, with the energy in units of `ħ H₀`. The waves are part of the content, and their energy stands in the equation without time beside the one of bodies and light. So the equation contains their action on the mean size. The theorem shows that this action is small if the spread of their energy is small.

**What is proved** (`with_waves`). `Ψ` is any solution of the equation without time of such a universe, with any finite number of waves and any amounts of matter and light. Its expanding and its contracting part follow Schrödinger's equation, with the waves of gravity in it, up to an error of the order `1 / K`.

So waves of gravity are no obstacle for the time that comes out of the size. The expansion makes quanta of gravity, and this process is contained in the state without time. See `gravity.py`.

One wave of 100 hertz with about one quantum has a spread of `10⁻⁴¹` Planck energies. The bound needs a spread below one. All waves of gravity of our universe together, if they are random, have a spread far above it. So the theorem covers single waves and not this whole background.

What this does not show. The waves are weak: only the lowest order is used, and they do not act on each other. What is left out by this is of the order `1 / √K` by counting powers, so more than the error of the theorem. The theorem is about this shortened equation. `Γ j` and `P j` are bounded, so there is a highest number of quanta, and the number in the error grows with it. That the total momentum of everything has to be zero is not asked. The first size is above zero. Waves of the density of matter are left out. -/
namespace Weakwaves
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Everyuniverse Everyage Amounts Anycontent Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {J : Type*} [Fintype J]

/-- **The energy of a content with weak waves of gravity.** `H` is the inner energy of bodies at rest and `L` the energy of light. Each wave `j` of gravity has the strength `Γ j`, the momentum `P j` that belongs to it, and the wave number `n j`. Relativity gives the wave the energy `(P² / a² + n² a² Γ²) / 2` for conformal time. -/
noncomputable def wavy (H L : W →L[ℂ] W) (n : J → ℝ) (P Γ : J → W →L[ℂ] W) (a : ℝ) : W →L[ℂ] W :=
  filled H L a + ∑ j, (1 / 2 : ℝ) • ((a ^ 2)⁻¹ • (P j ∘L P j) + (a ^ 2 * n j ^ 2) • (Γ j ∘L Γ j))

/-- Its slope in the size. -/
noncomputable def wavyS (H : W →L[ℂ] W) (n : J → ℝ) (P Γ : J → W →L[ℂ] W) (a : ℝ) : W →L[ℂ] W :=
  H + ∑ j, (1 / 2 : ℝ) • ((-(2 * a) / (a ^ 2) ^ 2) • (P j ∘L P j) + (2 * a * n j ^ 2) • (Γ j ∘L Γ j))

/-- `wavyS` is the slope of `wavy`. -/
theorem wavy_moves (H L : W →L[ℂ] W) (n : J → ℝ) (P Γ : J → W →L[ℂ] W) {a : ℝ} (a0 : 0 < a) : HasDerivAt (wavy H L n P Γ) (wavyS H n P Γ a) a := by
  have sq : HasDerivAt (fun a : ℝ => a ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
  have f : HasDerivAt (filled H L) H a := by
    have := ((hasDerivAt_id a).smul_const H).add_const L
    rwa [one_smul] at this
  have w : ∀ j ∈ (Finset.univ : Finset J), HasDerivAt (fun a : ℝ => (1 / 2 : ℝ) • ((a ^ 2)⁻¹ • (P j ∘L P j) + (a ^ 2 * n j ^ 2) • (Γ j ∘L Γ j))) ((1 / 2 : ℝ) • ((-(2 * a) / (a ^ 2) ^ 2) • (P j ∘L P j) + (2 * a * n j ^ 2) • (Γ j ∘L Γ j))) a := fun j _ =>
    ((((sq.inv (by positivity)).smul_const (P j ∘L P j)).add ((sq.mul_const (n j ^ 2)).smul_const (Γ j ∘L Γ j))).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have := f.add (HasDerivAt.sum w)
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  simp only [wavy, Pi.add_apply, Finset.sum_apply]

/-- The slope is continuous. -/
theorem wavyS_cont (H : W →L[ℂ] W) (n : J → ℝ) (P Γ : J → W →L[ℂ] W) {α β : ℝ} (α0 : 0 < α) : ContinuousOn (wavyS H n P Γ) (Icc α β) := by
  unfold wavyS
  refine continuousOn_const.add (continuousOn_finset_sum _ fun j _ => ContinuousOn.const_smul (ContinuousOn.add (ContinuousOn.smul (ContinuousOn.div (by fun_prop) (by fun_prop) fun a ha => ?_) continuousOn_const) (ContinuousOn.smul (by fun_prop) continuousOn_const)) _)
  have := α0.trans_le ha.1
  positivity

variable [CompleteSpace W]

/-- The square of a quantity is a quantity. -/
theorem square_self {A : W →L[ℂ] W} (s : adjoint A = A) : adjoint (A ∘L A) = A ∘L A := by rw [adjoint_comp, s]

/-- The energy is a quantity. -/
theorem wavy_self {H L : W →L[ℂ] W} (sH : adjoint H = H) (sL : adjoint L = L) (n : J → ℝ) {P Γ : J → W →L[ℂ] W} (sP : ∀ j, adjoint (P j) = P j) (sΓ : ∀ j, adjoint (Γ j) = Γ j) (a : ℝ) : adjoint (wavy H L n P Γ a) = wavy H L n P Γ a := by
  have real : ∀ (c : ℝ) (A : W →L[ℂ] W), adjoint A = A → adjoint (c • A) = c • A := fun c A h => by rw [← Complex.coe_smul, map_smulₛₗ, h, Complex.conj_ofReal]
  rw [wavy, map_add, map_sum, filled_self sH sL]
  congr 1
  refine Finset.sum_congr rfl fun j _ => real _ _ ?_
  rw [map_add, real _ _ (square_self (sP j)), real _ _ (square_self (sΓ j))]

variable {I : Type*} [Fintype I] [DecidableEq I] {Q : I → W →L[ℂ] W} {k e α β : ℝ} {r m : I → ℝ} {H L : W →L[ℂ] W} {n : J → ℝ} {P Γ : J → W →L[ℂ] W}

/-- **In every state of a universe with weak waves of gravity, everything in it follows Schrödinger's equation.** `Ψ` is any solution of the equation without time. Its content are bodies at rest, light, and any finite number of weak waves of gravity. The amounts `i` of matter and light can be spread. For each amount the expanding and the contracting part follow Schrödinger's equation with the waves of gravity in it, and questions find a mixture (`Timely`). `C` depends neither on the state nor on `K`. -/
theorem with_waves (ab : α < β) (α0 : 0 < α) (pos : ∀ i, ∀ a ∈ Icc α β, 0 < friedmann (r i) (m i) k e a) (s : Sorted Q) (sH : adjoint H = H) (sL : adjoint L = L) (sP : ∀ j, adjoint (P j) = P j) (sΓ : ∀ j, adjoint (Γ j) = Γ j)
    (qH : ∀ i x, Q i (H x) = H (Q i x)) (qL : ∀ i x, Q i (L x) = L (Q i x)) (qP : ∀ i j x, Q i (P j x) = P j (Q i x)) (qΓ : ∀ i j x, Q i (Γ j x) = Γ j (Q i x))
    {f f₁ : ℝ → ℝ} (df : ∀ a ∈ Icc α β, HasDerivAt f (f₁ a) a) (cf : ContinuousOn f₁ (Icc α β)) :
    ∃ σ : I → ℝ → ℝ, (∀ i, σ i α = 0) ∧ (∀ i, ∀ a ∈ Icc α β, HasDerivAt (σ i) (speed (r i) (m i) k e a) a) ∧
      ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ G : ℝ → W, Wide K (fun i => speed (r i) (m i) k e) Q (wavy H L n P Γ) α β Ψ G →
        ∃ v w : I → ℝ → W, Timely K C (fun i => speed (r i) (m i) k e) σ Q (wavy H L n P Γ) f α β Ψ G v w := by
  have cf₂ : Continuous (fried₂ k e) := by unfold fried₂; fun_prop
  choose p₁ p₂ dp dp₁ cp₂ using fun i => root (pos i) (fun a _ => fried_moves (r i) (m i) k e a) (fun a _ => fried₁_moves (m i) k e a) cf₂.continuousOn
  refine any_content ab (fun i a ha => Real.sqrt_pos.mpr (pos i a ha)) dp dp₁ cp₂ (fun a _ => wavy_self sH sL n sP sΓ a) (fun a ha => wavy_moves H L n P Γ (α0.trans_le ha.1)) (wavyS_cont H n P Γ α0) s (fun i a _ x => ?_) df cf
  have sm : ∀ (c : ℝ) (x : W), Q i (c • x) = c • Q i x := fun c x => by rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  simp only [wavy, filled, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, map_add, map_sum, sm, qH, qL, qP, qΓ]

#print axioms wavy_moves
#print axioms wavyS_cont
#print axioms square_self
#print axioms wavy_self
#print axioms with_waves
end Weakwaves
