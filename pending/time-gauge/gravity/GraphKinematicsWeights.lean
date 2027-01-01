import GraphKinematicsOperators

/-! # Derive all two-lapse integrability requirements from two local positions -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

open MeasureTheory MovingGauge
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {γ : Measure E} [IsProbabilityMeasure γ] {j : H →L[ℝ] E}
    {J B C X : ℝ}
open TorusSpace LapseShell LapseShell.Torus LapseShell.Torus.Face
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {D Ω Z X₀ : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [MeasurableSpace Ω] {μ : Measure Ω} {s : Positions D (Lp ℂ 2 μ)}

namespace Charted
variable {k : Kinetic D Z X₀} (p : Charted s k γ j J)

omit [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [Nontrivial E] [BorelSpace H] in
private theorem observable_weight {M : Ω → ℝ} {r : D}
    (he : ∀ᵐ z ∂μ, p.value r z = ((M z)^2:ℝ))
    {x y : Lp ℂ 2 μ} (hy : ∀ᵐ z ∂μ, y z = p.value r z * x z) :
    Integrable (fun z => (M z)^2 * ρ x z) μ := by
  apply (L2.integrable_inner (𝕜:=ℂ) x y).re.congr
  filter_upwards [hy,he] with z hv hw
  change (⟪x z,y z⟫_ℂ).re = _
  have hi : (⟪x z,x z⟫_ℂ).re = ρ x z := inner_self_eq_norm_sq (𝕜:=ℂ) (x z)
  rw [hv,hw,←smul_eq_mul,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hi]

theorem on_output {M : Ω → ℝ} {r : D}
    (he : ∀ᵐ z ∂μ, p.value r z = ((M z)^2:ℝ)) (a : D) (N : R) :
    Integrable (fun z => (M z)^2 * ρ (p.normal N (s.insertion a)) z) μ := by
  obtain ⟨y,hy⟩ := p.positions N a r
  exact p.observable_weight he hy

/-- Use r = ∫v² and l = ∫((1+cos x₀)v q⁰⁰)² on the observed chart.
This version has no moment assumptions, including on Hamiltonian outputs. -/
theorem local_failure (a : D) (hne : s.J a ≠ 0)
    (hp : ∀ z, 0 < (p.v z).A L₀)
    (m : Ω → Flux) (b : Ω → Volume) (hc : ∀ z, Column (m z) (b z))
    {r l : D}
    (hv : ∀ᵐ z ∂μ, p.value r z = (((p.v z).bound)^2:ℝ))
    (hb : ∀ᵐ z ∂μ, p.value l z = (((b z).bound)^2:ℝ))
    (β : ℝ) :
    ∃ u w : R, (s.skew (p.normal L₀) (p.normal M₀) a (k.P u) (k.P w)).re ≠
      β * line.spatial p.v m (s.J a) 0 u w :=
  p.failure a hne hp (p.observable_weight (M:=fun z => (p.v z).bound) hv (p.read r a))
    (fun N _ => p.on_output (M:=fun z => (p.v z).bound) hv a N)
    m b hc (p.observable_weight (M:=fun z => (b z).bound) hb (p.read l a)) β

end Charted
#print axioms Charted.on_output
#print axioms Charted.local_failure
end ADM.GraphKinematics
