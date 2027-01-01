import GowdyCrossDevelopment

/-! # Full global Cauchy criterion for marked two-polarization vacuum Gowdy data -/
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

theorem Completion.transfer (k : Completion L φ' ψ' γ') (hL : 0 < L)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hφ' : Smooth2 φ') (hψ' : Smooth2 ψ')
    (hw : Waves φ ψ) (he : ∀ p : ℝ × ℝ, 0 < p.1 → φ p = φ' p ∧ ψ p = ψ' p) :
    Completion L φ ψ γ' := by
  refine ⟨k.smooth,k.periodic,
    (Scale.vacuum_iff hL hφ.regular hψ.regular k.smooth.regular).mpr ?_⟩
  have hf := fun p hp => (he p hp).1
  have hg := fun p hp => (he p hp).2
  intro p hp
  refine ⟨(hw p hp).1,(hw p hp).2,?_⟩
  have h := (k.equations hL hφ' hψ' p hp).2.2
  simpa only [density,current,weight,Gowdy.energy,Gowdy.flux,hf p hp,dt_congr hf p hp,dx_congr hf p hp,
    dt_congr hg p hp,dx_congr hg p hp] using h

theorem Development.unique (h : Development ε L R m d j φ ψ γ)
    (k : Development ε L R m d j φ' ψ' γ') (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    EqOn φ φ' halfPlane ∧ EqOn ψ ψ' halfPlane ∧ EqOn γ γ' halfPlane := by
  have he := h.fields k hε hL hR
  have ht := (slice_trace hε hL hR).mp h.slice
  have ht' := (slice_trace hε hL hR).mp k.slice
  have hp : Cauchy.Trace (original ε L R d) (R/L) φ :=
    fun x => ⟨(ht x).1,(ht x).2.1⟩
  have hp' : Cauchy.Trace (original ε L R d) (R/L) φ' :=
    fun x => ⟨(ht' x).1,(ht' x).2.1⟩
  have hh := k.metric.transfer hL h.phi h.psi k.phi k.psi (h.metric.waves hL h.phi h.psi) he
  refine ⟨fun p hz => (he p hz).1,fun p hz => (he p hz).2,
    h.metric.unique_pi hh hε hL hR h.phi h.psi ?_⟩
  rw [h.scale,← k.scale,ArealReduction.piAt_eq hp,ArealReduction.piAt_eq hp']

/-- Existence and uniqueness in the marked areal chart on **all** positive times.
Only the sum of the two translation charges is constrained. -/
theorem cauchy_iff (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (m : ℝ) :
    d.Circle ∧ j.Circle ∧ d.momentum + j.momentum = 0 ↔
      ∃ φ ψ γ, Development ε L R m d j φ ψ γ ∧ AreaEvolution ε L φ ψ γ ∧
        ∀ f g a, Development ε L R m d j f g a →
          EqOn φ f halfPlane ∧ EqOn ψ g halfPlane ∧ EqOn γ a halfPlane := by
  constructor
  · rintro ⟨hd,hj,hz⟩
    obtain ⟨φ,ψ,γ,h,ha⟩ := develop hε hL hR hd hj hz m
    exact ⟨φ,ψ,γ,h,ha,fun _ _ _ k => h.unique k hε hL hR⟩
  · rintro ⟨_,_,_,h,_⟩
    exact h.admissible hL hR

#print axioms Completion.transfer
#print axioms Development.unique
#print axioms cauchy_iff

end ADM.Gowdy.Cross.Canonical
