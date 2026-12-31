import GraphKinematicsVolume

/-! # Failure of the normal-normal relation already on local volume readings -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

open TorusSpace MeasureTheory LapseShell LapseShell.Torus LapseShell.Torus.Face
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {D Ω : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [MeasurableSpace Ω] {μ : Measure Ω} {s : Positions D (Lp ℂ 2 μ)}

namespace VolumeSector
variable (c : VolumeSector s) (a : D)

/-- The conclusion is on *only* the local volume labels. It does not use
any marker, or ask for a spatial generator on a Hamiltonian output. -/
theorem failure (ha : c.Ready a) (hne : s.J a ≠ 0)
    (hp : ∀ z, 0 < (c.v z).A L₀)
    (hv : Integrable (fun z => (c.v z).bound^2 * ρ (s.J a) z) μ)
    (hd : ∀ N, line.pulses.pulse N →
      Integrable (fun z => (c.v z).bound^2 * ρ (c.T N (s.insertion a)) z) μ)
    (m : Ω → Flux) (B : Ω → Volume) (hc : ∀ z, Column (m z) (B z))
    (hb : Integrable (fun z => (B z).bound^2 * ρ (s.J a) z) μ)
    (β : ℝ) :
    ∃ p l : R, (s.skew (c.T L₀) (c.T M₀) a (c.P p) (c.P l)).re ≠
      β * line.spatial c.v m (s.J a) 0 p l := by
  by_contra! he
  apply exact_pair (u:=c.study a) (β:=β) hne (c.probe a ha) hp hv hd hc hb
    c.nonzero (c.law a ha) (c.matched a ha)
  intro i p l
  rw [Subsingleton.elim i (0 : Fin 1),Cayley.form,c.hit,c.hit,c.hit,c.hit]
  simpa only [Positions.skew,Complex.sub_re] using he p l

end VolumeSector
#print axioms VolumeSector.failure
end ADM.GraphKinematics
