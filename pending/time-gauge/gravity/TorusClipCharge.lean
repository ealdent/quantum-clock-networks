import TorusClipTranslate

/-! # Exact translation invariance on the uniform finite domain -/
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


theorem translation (v : Point) (he : Ball s u.t (includeFinite S e))
    (hf : Ball s u.t (includeFinite S f)) (h : f = action v e) :
    u.H (includeFinite S f) = u.H (includeFinite S e) := by
  obtain ⟨hx,hp⟩ := shift_coordinates v he hf h
  have hz := shift_correction v he hf h
  have h₁ : (includeFinite S f).1 = (includeFinite S e).1 := by rw [h]; rfl
  have hq : u.q (includeFinite S f) = shifted v (u.q (includeFinite S e)) := by
    rw [u.physical_metric,u.physical_metric,shifted_scale,shifted_add,shifted_delta,hx,h₁]
  have hP : u.P (includeFinite S f) = shifted v (u.P (includeFinite S e)) := by
    rw [Atlas.P,Atlas.P,shifted_add,shifted_scale,hp,hz,h₁]
  rw [u.scale_law,u.scale_law,Atlas.scaleMomentum,Atlas.scaleMomentum,hq,hP,avg_pair_shift]

theorem translation_proj (v : Point) {y z : State} (he : Ball s u.t y)
    (hf : Ball s u.t z) (h : project S z = action v (project S y)) :
    u.H (cutoff S z) = u.H (cutoff S y) :=
  translation (u:=u) (e:=project S y) (f:=project S z) v (he.truncate S) (hf.truncate S) h

#print axioms translation
#print axioms translation_proj

end ADM.Quantum.TorusAtlas.Clip
