import TorusDefectUnique

/-! # The quantum current at infinity is the chart constraint at any localized endpoint -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite.Packet (ChargeTight)
open AntiWick.Infinite.Packet.Chart (canonical outside_recovers_charge)
open AntiWick.Infinite.Packet.Charge (eventually_probability)
variable {ψ φ : ℝ → ↥neutral} {q v T : ℝ} {j : I} {d : TorusAtlas.State}
    {ha : Window u a}

theorem proper_filter : NeBot limitFilter := by
  rw [neBot_iff,ne_eq,← eventually_false_iff_eq_bot]
  intro he
  obtain ⟨_,h⟩ := (eventually_curry_iff.mp he).exists
  exact h.exists.choose_spec

theorem Escaped.unique (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hx : Escaped ψ j q) (hy : Escaped ψ j v) : q = v := by
  letI := proper_filter
  exact Tail.unique ((small_h.eventually self_mem_nhdsWithin).mono fun i hi =>
    hu i.2 hi) hx hy

theorem escaped_chart (hd : Ball s u.t d) (hp : Localized (canonical b ρ d.2.1 d.2.2) ψ)
    (j : I) : Escaped ψ j (u.charge d j) := by
  intro δ hδ η hη
  rw [eventually_curry_iff]
  filter_upwards [outside_recovers_charge b ρ u hd hp j hδ] with S hS
  filter_upwards [eventually_probability.mp hS η hη] with h hh E he
  exact hh E (fun μ hμ => not_lt.mpr (he μ hμ))

theorem Escaped.motion (ht : Escaped ψ j q)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), Moves ha T h (ψ h) (φ h)) :
    Escaped φ j q :=
  Tail.propagate ht large_sections (small_h.eventually self_mem_nhdsWithin)
    (small_h.eventually hm)

theorem conserved {d' : TorusAtlas.State} {e : ScaleTT.Frame} {σ : TorusQuantum.Width}
    (hd : Ball s u.t d) (hd' : Ball s u.t d')
    (hp : Localized (canonical b ρ d.2.1 d.2.2) ψ)
    (hq : Localized (canonical e σ d'.2.1 d'.2.2) φ)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), Moves ha T h (ψ h) (φ h)) :
    u.charge d = u.charge d' :=
  funext fun j => Escaped.unique hq.unit ((escaped_chart hd hp j).motion hm)
    (escaped_chart hd' hq j)

#print axioms proper_filter
#print axioms escaped_chart
#print axioms Escaped.motion
#print axioms conserved

end ADM.Quantum.TorusAtlas.Clip.Defect
