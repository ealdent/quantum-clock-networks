import Crossings
import Moststates

/- **Each history counted once.**

`Moststates` and `Mostgood` count the starts of a grid in a whole region, so a history counts as often as it passes places of the grid. `Crossings` counts the starts on one surface `q o = c₀` with the rate at which their histories cross it, so each history counts once for each crossing. There the histories, the packets and two estimates are hypotheses. Here they are made and proved, so that only the equation and the set of starts are left.

**What is proved.** There is one equation without time with smooth coefficients, for example the sum of the equations of all places with any lapse (`Anylapse.total`). `Z` is a closed and bounded set of starts from which the histories last for the time `T`. For every `K ≥ 1` and every state that obeys the equation: the starts of a grid that lie on the surface and in `Z`, and from which the content does not follow Schrödinger's equation with the relative error `r / √K`, carry together a flow of at most `C / r²` times the weight of the state in a layer of the thickness `1 / √K` at the surface, up to the whole of the state over `K ^ j` (`once_each`). The flow of a start is the speed across the surface times the square of what the state says there. By `Crossings.flow_surface` the flows of all starts on the surface, with their signs, add up to the flow of the state through the surface.

**What this does not show.** The layer is not always bounded by the flow: a state that moves along the surface has a layer and no flow. The starts in `Z` have bounded momenta. A history that crosses the surface twice counts twice. The surface is one on which one of the variables is constant. -/
namespace Onceeach
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Historywave Anylaw Anyhistory Anyevolution Anypart Manystarts Manytones Fromstart Mostof Familypackets Crossings

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Few bad histories, each counted once.** From each start in the closed and bounded set `Z` a history of the law `L` lasts for the time `T`. There are packets along these histories and numbers `μ > 0` and `C`, such that for every `K ≥ 1` and every continuous state that obeys the equation near the histories: take finitely many starts of a grid with places on the surface `q o = a₀ o` that lie in `Z` and from which the content does not follow Schrödinger's equation with the relative error `r / √K`. The speeds of their histories across the surface, times the squares of what the state says there, add up to at most `C / r²` times the weight of the state in the layer at the surface, and the whole of the state over `K ^ j`. -/
theorem once_each [CompleteSpace W] {L : Law ι W} {n j : ℕ} (o : L.Smooth n) (self : ∀ q x y, ⟪L.energy q x, y⟫_ℂ = ⟪x, L.energy q y⟫_ℂ) (many : 3 * Fintype.card ι + 2 * j ≤ 2 * n) {T : ℝ} (T0 : 0 ≤ T) {Z : Set ((ι → ℝ) × (ι → ℝ))} (hZ : IsCompact Z)
    (histories : ∀ z ∈ Z, ∃ q p, Motion L T q p ∧ q 0 = z.1 ∧ p 0 = z.2) {R : ℝ} (R0 : 0 < R) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (e : ι) :
    ∃ q p M c A, Flows L T Z q p M c A ∧ Begins Z M₀ q p M c A ∧ ∃ μ C, 0 < μ ∧ 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ B, MeasurableSet B → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ z ∈ Z, tube T R (q z) ⊆ B ∧ Obeys L K (tube T R (q z)) Ψ) →
      ∀ r, 0 < r → ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, x.1 e = 0 ∧ start K R a₀ k₀ x ∈ Z ∧ ¬Schrodinger (fun s => L.energy (q (start K R a₀ k₀ x) s)) T (r / √K) (answer K R q p M c A Ψ (start K R a₀ k₀ x))) →
        ∑ x ∈ G, |speed L (start K R a₀ k₀ x).2 (start K R a₀ k₀ x).1 e| * ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ ^ 2 ≤ C / r ^ 2 * (layer μ K (a₀ e) e B Ψ + (∫ q in B, ‖Ψ q‖ ^ 2) / K ^ j) := by
  obtain ⟨q, p, M, c, A, F, be⟩ := flows_starts o T0 hZ histories even₀ wide
  obtain ⟨μ, μ0, low⟩ := hold_low wide
  have moves : Changes L n T R Z q p M c A := fun m => by
    obtain ⟨C, C0, h⟩ := Allneighbours.neighbours_move F o R0 m
    exact ⟨C, C0, fun K K1 Ψ cΨ z hz so l hl => ⟨Allneighbours.neighbours_cont F o R0 K cΨ hz l, h K K1 Ψ cΨ z hz so l hl⟩⟩
  obtain ⟨b, hb⟩ := (F.compact.prod isCompact_Icc).exists_bound_of_continuousOn (o.energy.continuous.comp_continuousOn F.place)
  obtain ⟨S, hS⟩ := hZ.exists_bound_of_continuousOn ((speed_both o e).continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
  obtain ⟨C, C0, h⟩ := few_bad_crossings many T0 R0 moves (Allneighbours.neighbours_le F R0) F μ0 low be (e := |b|) (abs_nonneg b) (fun z hz s hs => (hb (z, s) ⟨hz, hs⟩).trans (le_abs_self b)) (fun z _ s _ => self _) e (S := S) fun z hz => by
    have := hS z hz
    rwa [Real.norm_eq_abs] at this
  refine ⟨q, p, M, c, A, F, be, μ / 4, C, by positivity, C0, fun K K1 Ψ cΨ B mB iB inside r r0 a₀ k₀ G hG => ?_⟩
  have sol : ∀ z ∈ Z, ∃ φ : ℝ → W, φ 0 = answer K R q p M c A Ψ z 0 ∧ Continuous φ ∧ ∀ s ∈ Icc 0 T, HasDerivAt φ (-(Complex.I • L.energy (q z s) (φ s))) s := fun z hz => Anylapse.evolves T0 (o.energy.continuous.comp_continuousOn (F.moves z hz).cont) _
  choose! φ f₁ f₂ f₃ using sol
  refine h K K1 Ψ cΨ B mB iB inside φ (fun z hz => ⟨(f₂ z hz).continuousOn, fun s hs => f₃ z hz s (Ioo_subset_Icc_self hs), f₁ z hz⟩) a₀ k₀ G (fun x hx => (hG x hx).2.1) (fun x hx => (hG x hx).1) r r0 G subset_rfl fun x hx => ?_
  obtain ⟨-, hz, no⟩ := hG x hx
  by_contra all
  push_neg at all
  exact no ⟨φ _, (f₂ _ hz).continuousOn, fun s hs => f₃ _ hz s (Ioo_subset_Icc_self hs), f₁ _ hz, all⟩

#print axioms once_each
end Onceeach
