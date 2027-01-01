import Anytime

/- **Many starts at once.**

`Anytime.any_time` is about one history. To say something about a whole state, all histories that start in a bounded region have to be treated together, with numbers that do not depend on the start. This file says what a family of histories with their packets is (`Flows`). -/
namespace Manystarts
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Movingwave Historywave Anylaw Anyhistory Anyevolution Anypart

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **A family of histories with their packets.** For each `z` in the closed and bounded set `Z` there is a history of the heavy variables and a packet along it. Everything depends continuously on the start and on the moment, and the packets are never wider than a fixed number. -/
structure Flows (L : Law ι W) (T : ℝ) {P : Type*} [TopologicalSpace P] (Z : Set P) (q p : P → ℝ → ι → ℝ) (M : P → ℝ → ι → ι → ℂ) (c : P → ℝ → ℂ) (A : P → ℝ → ℝ) : Prop where
  compact : IsCompact Z
  moves : ∀ z ∈ Z, Motion L T (q z) (p z)
  goes : ∀ z ∈ Z, Goes L T (q z) (p z) (M z) (c z) (A z)
  place : ContinuousOn (fun y : P × ℝ => q y.1 y.2) (Z ×ˢ Icc 0 T)
  push : ContinuousOn (fun y : P × ℝ => p y.1 y.2) (Z ×ˢ Icc 0 T)
  width : ContinuousOn (fun y : P × ℝ => M y.1 y.2) (Z ×ˢ Icc 0 T)
  number : ContinuousOn (fun y : P × ℝ => c y.1 y.2) (Z ×ˢ Icc 0 T)
  held : ∃ μ, 0 < μ ∧ ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x : ι → ℝ, μ * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M z s i j).im * x j

/-- The packet at the start: its middle is `a`, its momentum is `k`, and its shape is `M₀`. -/
noncomputable def begun (K R : ℝ) (M₀ : ι → ι → ℂ) (Ψ : (ι → ℝ) → W) (a k : ι → ℝ) (l : List ι) : W :=
  beside K R (fun _ => a) (fun _ => k) (fun _ => M₀) (fun _ => 1) (fun _ => 0) Ψ 0 l

omit [DecidableEq ι] in
/-- What a family says at the start depends only on the values there. -/
theorem begun_is {K R : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} {Ψ : (ι → ℝ) → W} {a k : ι → ℝ} {M₀ : ι → ι → ℂ} (ha : q₀ 0 = a) (hk : p 0 = k) (hM : M 0 = M₀) (hc : c 0 = 1) (hA : A 0 = 0) (l : List ι) :
    beside K R q₀ p M c A Ψ 0 l = begun K R M₀ Ψ a k l := by
  simp only [begun, beside, packet, ha, hk, hM, hc, hA]

#print axioms begun_is
end Manystarts
