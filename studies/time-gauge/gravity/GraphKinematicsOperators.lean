import GraphKinematicsSymbol

/-! # Gaussian kinematics for the pointwise ADM symbol -/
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

/-- Ambient chart data for every lapse. Weight and totality tests pertain
to the ordinary position representation. -/
structure Charted (s : Positions D (Lp ℂ 2 μ)) (k : Kinetic D Z X₀)
    (γ : Measure E) [IsProbabilityMeasure γ] (j : H →L[ℝ] E) (J : ℝ) where
  atlas : ∀ N, Gaussian.Atlas s (k.Γ N) γ j J
  W : R → s.Potential
  value : D → Ω → ℂ
  read : ∀ p a, ∀ᵐ z ∂μ, s.J (p*a) z = value p z * s.J a z
  total : ∀ p, s.Total p
  real : ∀ p, star (k.P p) = k.P p
  v : Ω → Volume
  volume : ∀ p, ∀ᵐ z ∂μ, value (k.P p) z = ((v z).A p:ℂ)

namespace Charted
variable {k : Kinetic D Z X₀} (p : Charted s k γ j J)

def normal (N : R) : s.Operator := ((p.atlas N).realize (p.W N)).choose

theorem develops (N : R) : s.Develops (k.Γ N) (p.W N) (p.normal N) :=
  ((p.atlas N).realize (p.W N)).choose_spec.1

theorem closable (N : R) {x y z : Lp ℂ 2 μ}
    (hy : (x,y) ∈ s.closedGraph (p.normal N)) (hz : (x,z) ∈ s.closedGraph (p.normal N)) :
    y=z := s.single (p.develops N) hy hz

theorem positions (N : R) (a b : D) :
    ∃ y : Lp ℂ 2 μ, ∀ᵐ z ∂μ, y z = p.value b z * p.normal N (s.insertion a) z := by
  obtain ⟨y,hy⟩ := s.slot _ _ (p.develops N) ((p.atlas N).score (star a)) b
  exact ⟨y,s.pointwise (p.read b) (p.total b) hy⟩

theorem double (N : R) (r l a : D) :
    ∀ᵐ z ∂μ,
      p.normal N (s.insertion (r*(l*a))) z - p.value r z * p.normal N (s.insertion (l*a)) z -
        p.value l z * p.normal N (s.insertion (r*a)) z +
          p.value r z * p.value l z * p.normal N (s.insertion a) z =
        (-2:ℂ)*s.J ((k.Γ N).G r l*a) z :=
  (p.atlas N).pointwise p.value p.read p.total (p.develops N) r l a

def sector : VolumeSector s := k.sector p.v p.W p.normal p.develops p.real
    (fun l => p.total (k.P l)) (by
      intro l b
      filter_upwards [p.read (k.P l) b,p.volume l] with z h h'
      rw [h,h'])

/-- Every nonzero test with the two indicated moments witnesses a failure
on the local volume algebra. Neither a real test nor a bare kinetic
operator is required. -/
theorem failure (a : D) (hne : s.J a ≠ 0)
    (hp : ∀ z, 0 < (p.v z).A L₀)
    (hv : Integrable (fun z => (p.v z).bound^2 * ρ (s.J a) z) μ)
    (hd : ∀ N, line.pulses.pulse N →
      Integrable (fun z => (p.v z).bound^2 * ρ (p.normal N (s.insertion a)) z) μ)
    (m : Ω → Flux) (b : Ω → Volume) (hc : ∀ z, Column (m z) (b z))
    (hb : Integrable (fun z => (b z).bound^2 * ρ (s.J a) z) μ)
    (β : ℝ) :
    ∃ l r : R, (s.skew (p.normal L₀) (p.normal M₀) a (k.P l) (k.P r)).re ≠
      β * line.spatial p.v m (s.J a) 0 l r :=
  p.sector.failure a (fun N => (p.atlas N).score _) hne hp hv hd m b hc hb β

end Charted
#print axioms Charted.develops
#print axioms Charted.closable
#print axioms Charted.positions
#print axioms Charted.double
#print axioms Charted.failure
end ADM.GraphKinematics
