import TorusClipDomain
import TorusQuantumOrbit

/-! # The finite restriction of the common Hamiltonian respects the residual translations -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

open LatticeChart (shifted shifted_add shifted_delta shifted_scale avg_pair_shift)
open TorusQuantum (action orbit_field)

variable {S : Finset Site} {e f : TorusModuli.Input S}

theorem shift_coordinates (v : Point) (he : Ball s u.t (includeFinite S e))
    (hf : Ball s u.t (includeFinite S f)) (h : f = action v e) :
    u.X (includeFinite S f) = shifted v (u.X (includeFinite S e)) ∧
    u.K (includeFinite S f) = shifted v (u.K (includeFinite S e)) := by
  rw [u.X_eq he,u.X_eq hf,u.K_eq he,u.K_eq hf,h]
  exact ⟨(lift_field _).trans ((orbit_field v _).trans
    (congrArg (shifted v) (lift_field e.2.1).symm)),(lift_field _).trans
    ((orbit_field v _).trans (congrArg (shifted v) (lift_field e.2.2).symm))⟩

theorem shift_correction (v : Point) (he : Ball s u.t (includeFinite S e))
    (hf : Ball s u.t (includeFinite S f)) (h : f = action v e) :
    u.Z (includeFinite S f) = shifted v (u.Z (includeFinite S e)) := by
  obtain ⟨hx,hp⟩ := shift_coordinates v he hf h
  apply u.regular.aligned.eqv
  constructor
  · change (g (u.core (includeFinite S f))).q = shifted v (g (u.core (includeFinite S e))).q
    rw [u.metric,u.metric,hx,shifted_add,shifted_delta]
  · constructor
    · rw [hf.relaxed.amount,he.relaxed.amount,h]
      rfl
    · rw [hf.relaxed.momentum,he.relaxed.momentum,shifted_scale]
      rw [h] at hp ⊢
      exact congrArg (Real.exp (-(2*e.1)) • ·) hp

#print axioms shift_coordinates
#print axioms shift_correction

end ADM.Quantum.TorusAtlas.Clip
