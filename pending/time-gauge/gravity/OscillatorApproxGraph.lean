import OscillatorApproxSpin

/-! # Uniform graph convergence on a bounded band -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- The constraint residual uses the actual ambient derivative and the
limiting generator evaluated at the actual clock, not at the projection. -/
def residual (m c : ℝ) (F : R → P) (σ r : R) : Space :=
  (-Complex.I * (c:ℂ)) • derivative F σ r + embed (generator m (rate r σ) (F σ))

/-- Four errors at a single profile and direction, all in Hilbert norm. -/
structure Error (m c : ℝ) (σ₀ : R) (p : P) (F : R → P) (σ r : R) (ε : ℝ) : Prop where
  value : ‖embed (F σ) - state m c σ₀ σ (embed p)‖ < ε
  first : ‖derivative F σ r - _root_.deriv
    (fun t : ℝ => state m c σ₀ (σ + t • r) (embed p)) 0‖ < ε
  action : ‖embed (generator m (rate r σ) (F σ)) -
    embed (generator m (rate r σ) (onCore m c σ₀ σ p))‖ < ε
  equation : ‖residual m c F σ r‖ < ε

theorem Error.mono {m c ε δ : ℝ} {σ₀ σ r : R} {p : P} {F : R → P}
    (h : Error m c σ₀ p F σ r ε) (e : ε ≤ δ) : Error m c σ₀ p F σ r δ :=
  ⟨h.value.trans_le e,h.first.trans_le e,h.action.trans_le e,h.equation.trans_le e⟩

theorem Family.projected_deriv {K : Band} {f : R → P} {g : R → R → P}
    (A : Family K f g) (n : ℕ) (π : Projection) {σ r : R}
    (hσ : π.map σ = σ) (hr : π.map r = r) :
    derivative (fun τ => A.value n (π.map τ)) σ r = embed (A.slope n σ r) := by
  simp only [derivative,map_add,map_smul,hσ,hr]
  exact (A.germ n σ r).deriv.deriv

/-- The projection can be chosen after the scalar polynomial approximation.
It need only reproduce the input profile and direction. -/
theorem estimate (K : Band) (M : ℝ) (m : ℝ) {c : ℝ} (hc : c ≠ 0)
    (σ₀ : R) (p : P) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : R → P, (∀ π : Projection, Section (fun σ => A (π.map σ))) ∧
      ∀ (π : Projection) (x : Sample K M), π.map x.σ = x.σ → π.map x.r = x.r →
        Error m c σ₀ p (fun σ => A (π.map σ)) x.σ x.r ε := by
  obtain ⟨A⟩ := state_family K m c σ₀ p
  have b := A.tracks M
  have d := A.first M
  have g := b.apply_generator m (Sample.rates K M)
  have e := (d.smul (-Complex.I * (c:ℂ))).add g
  obtain ⟨n,hn,kn,gn,en⟩ :=
    ((b.strong ε hε).and ((d.strong ε hε).and ((g.strong ε hε).and (e.strong ε hε)))).exists
  refine ⟨A.value n,fun π => A.finite n π.finite,?_⟩
  intro π x hσ hr
  have diff := A.projected_deriv n π hσ hr
  constructor
  · rw [hσ,state_core]
    exact hn x
  · rw [diff,(state_derivative m c σ₀ x.positive x.r p).deriv]
    simpa only [map_smul] using kn x
  · rw [hσ]
    exact gn x
  · have z := state_equation m hc σ₀ x.positive x.r p
    rw [(state_derivative m c σ₀ x.positive x.r p).deriv] at z
    rw [residual,diff,hσ]
    simpa only [map_add,map_smul,z,sub_zero] using en x

#print axioms Family.projected_deriv
#print axioms estimate
end ADM.Quantum.HalfFock.Oscillator.Approx
