import Everyhistory

/- **One equation without time, of the most general kind.**

The earlier files have a flat space of heavy variables. Relativity does not. In its equation without time the metric on the space of the heavy variables depends on these variables. There is a shift, and the order of the factors is free. All this is in the following equation for the state `Ψ (q)`,

`K⁻² ∑ G ∂∂ Ψ + 2 i K⁻¹ ∑ b ∂ Ψ + … = V Ψ + 2 K⁻¹ h Ψ`.

`G` is the metric, `b` the shift, `V` the potential and `h` the energy of the content. All of them may depend on `q`. The dots stand for terms with fewer slopes or more powers of `K⁻¹`, and they depend on the order of the factors.

**What is defined here.** The equation is asked in its weak form (`Obeys`): the slopes stand at the wave one looks with (`turn`) and not at the state. So the state only has to be continuous. The equation is asked only in a bounded set `k` of the heavy variables. Nothing is said about the state elsewhere. That the usual form with slopes of the state gives the weak form is shown in `Strongweak`.

This file has only the definitions. What a state says about its content while the wave one looks with moves is proved in `Anytime` (`told_moves`, `any_time`). -/
namespace Anylaw
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave

/-- **The equation without time**, given by what stands in it. The terms `first`, `fade` and `tail` belong to the order of the factors. They stand in the weak form of the equation (`turn`). -/
structure Law (ι W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] where
  /-- The metric on the space of the heavy variables. -/
  metric : (ι → ℝ) → ι → ι → ℝ
  /-- The shift. -/
  shift : (ι → ℝ) → ι → ℝ
  /-- The potential. -/
  V : (ι → ℝ) → ℝ
  /-- The terms with one slope and the power two of `K⁻¹`. -/
  first : (ι → ℝ) → ι → ℝ
  /-- The term without a slope and with `i K⁻¹`. -/
  fade : (ι → ℝ) → ℝ
  /-- The term without a slope and with the power two of `K⁻¹`. -/
  tail : (ι → ℝ) → ℝ
  /-- The energy of the content. -/
  energy : (ι → ℝ) → W →L[ℂ] W

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Everything in the equation is smooth enough: three orders more than `n` for what decides the histories, one more for the rest. -/
structure Law.Smooth (L : Law ι W) (n : ℕ) : Prop where
  metric : ∀ i j, ContDiff ℝ (n + 3 : ℕ) fun q => L.metric q i j
  shift : ∀ i, ContDiff ℝ (n + 3 : ℕ) fun q => L.shift q i
  V : ContDiff ℝ (n + 3 : ℕ) L.V
  first : ∀ i, ContDiff ℝ (n + 1 : ℕ) fun q => L.first q i
  fade : ContDiff ℝ (n + 1 : ℕ) L.fade
  tail : ContDiff ℝ (n + 1 : ℕ) L.tail
  energy : ContDiff ℝ (n + 1 : ℕ) L.energy
  even : ∀ q i j, L.metric q i j = L.metric q j i

/-- **The equation turned around**, so that it acts on the wave `f` one looks with. `f₁ i` and `f₂ i j` are the slopes of `f`. -/
noncomputable def turn (L : Law ι W) (K : ℝ) (f : (ι → ℝ) → ℂ) (f₁ : ι → (ι → ℝ) → ℂ) (f₂ : ι → ι → (ι → ℝ) → ℂ) (q : ι → ℝ) : ℂ :=
  (K : ℂ)⁻¹ ^ 2 * (∑ i, ∑ j, (L.metric q i j : ℂ) * f₂ i j q + ∑ i, (L.first q i : ℂ) * f₁ i q + (L.tail q : ℂ) * f q)
    - 2 * Complex.I * (K : ℂ)⁻¹ * (∑ i, (L.shift q i : ℂ) * f₁ i q + (L.fade q : ℂ) * f q) - (L.V q : ℂ) * f q

/-- A wave `f` that one can look with: it has continuous slopes `f₁` and `f₂` and is zero outside `k`. -/
structure Test [DecidableEq ι] (k : Set (ι → ℝ)) (f : (ι → ℝ) → ℂ) (f₁ : ι → (ι → ℝ) → ℂ) (f₂ : ι → ι → (ι → ℝ) → ℂ) : Prop where
  cont : Continuous f
  cont₁ : ∀ i, Continuous (f₁ i)
  cont₂ : ∀ i j, Continuous (f₂ i j)
  zero : ∀ q ∉ k, f q = 0
  zero₁ : ∀ i, ∀ q ∉ k, f₁ i q = 0
  zero₂ : ∀ i j, ∀ q ∉ k, f₂ i j q = 0
  slope : ∀ i, Slope (along i) f (f₁ i)
  slope₁ : ∀ i j, Slope (along j) (f₁ i) (f₂ i j)

/-- **The state obeys the equation without time** in the set `k`, whatever wave one looks with. -/
def Obeys [DecidableEq ι] (L : Law ι W) (K : ℝ) (k : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) : Prop :=
  ∀ f f₁ f₂, Test k f f₁ f₂ → ∫ q, turn L K f f₁ f₂ q • Ψ q = (2 * (K : ℂ)⁻¹) • ∫ q, f q • L.energy q (Ψ q)


end Anylaw
