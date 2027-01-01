import GowdyCrossData

/-! # From unrestricted periodic canonical data with one charge to a vacuum metric -/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Cauchy Real Set
open ArealCanonical (Q P)
open ArealForm (u)
open ArealReduction (piAt original)
variable {L R ε m : ℝ} {φ ψ γ φ' ψ' γ' : Field} {d j : Data}

/-- Initial canonical data, periodic regularity, metric vacuum equations and one
scale-momentum value. No reduced evolution equations are assumed. -/
structure Development (ε L R m : ℝ) (d j : Data) (φ ψ γ : Field) : Prop where
  phi : Smooth2 φ
  psi : Smooth2 ψ
  period_phi : Periodic φ
  period_psi : Periodic ψ
  slice : Slice ε L R φ ψ d j
  metric : Completion L φ ψ γ
  scale : piAt ε L φ γ R = m

theorem Development.waves (h : Development ε L R m d j φ ψ γ) (hL : 0 < L) :
    Char.Waves φ ψ := by
  have hw := h.metric.waves hL h.phi h.psi
  exact ⟨h.phi,h.psi,h.period_phi,h.period_psi,fun p hp => (hw p hp).1,
    fun p hp => (hw p hp).2⟩

theorem Development.admissible (h : Development ε L R m d j φ ψ γ)
    (hL : 0 < L) (hR : 0 < R) : d.Circle ∧ j.Circle ∧ d.momentum + j.momentum = 0 := by
  obtain ⟨hd,hj⟩ := h.slice.circle hL hR h.period_phi h.period_psi
  rw [← translation_eq]
  exact ⟨hd,hj,h.slice.translation_zero hL hR h.phi.regular h.metric.smooth.regular
    (h.metric.equations hL h.phi h.psi) h.period_phi h.metric.periodic⟩

theorem develop (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hd : d.Circle) (hj : j.Circle) (hz : d.momentum + j.momentum = 0) (m : ℝ) :
    ∃ φ ψ γ, Development ε L R m d j φ ψ γ ∧ AreaEvolution ε L φ ψ γ := by
  obtain ⟨φ,ψ,hw,ht,_⟩ := Char.solve (div_pos hR hL)
    (ArealReduction.original_circle ε L R hd) (second_circle ε L R hd hj)
  have hs := (slice_trace hε hL hR).mpr ht
  have he := (pair_iff hε hL hw.phi hw.psi).mpr
    (fun p hp => ⟨hw.one p hp,hw.two p hp⟩)
  rw [← translation_eq] at hz
  obtain ⟨hg,ha,hp⟩ := hs.recover hε hL hR hw.phi hw.psi hw.period_phi hw.period_psi he hz m
  exact ⟨φ,ψ,_,⟨hw.phi,hw.psi,hw.period_phi,hw.period_psi,hs,hg,hp⟩,ha⟩

theorem Development.fields (h : Development ε L R m d j φ ψ γ)
    (k : Development ε L R m d j φ' ψ' γ') (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    ∀ p : ℝ × ℝ, 0 < p.1 → φ p = φ' p ∧ ψ p = ψ' p :=
  (h.waves hL).unique (k.waves hL) Char.unique (div_pos hR hL)
    ((slice_trace hε hL hR).mp h.slice) ((slice_trace hε hL hR).mp k.slice)

#print axioms Development.waves
#print axioms Development.admissible
#print axioms develop
#print axioms Development.fields

end ADM.Gowdy.Cross.Canonical
