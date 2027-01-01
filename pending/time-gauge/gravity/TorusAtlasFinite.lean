import TorusAtlasCharge

/-! # Physical finite-dimensional coordinates, embedded with their actual amplitudes -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open TorusModuli (lengthAngle xAngle pAngle homAngle waveAngle Input Inside)
open LatticeAtlas (toSequence truncated synthesis toSequence_coeff)
variable {S : Finset Site}

def liftCoord (S : Finset Site) : TorusModuli.Coord S →L[ℝ] Coord :=
  (homAngle S).prod ((toSequence S).comp (waveAngle S))

def includeFinite (S : Finset Site) : Input S →L[ℝ] State :=
  (lengthAngle S).prod (((liftCoord S).comp (xAngle S)).prod ((liftCoord S).comp (pAngle S)))

theorem includeFinite_apply (e : Input S) :
    includeFinite S e = (e.1,(e.2.1.1,toSequence S e.2.1.2),(e.2.2.1,toSequence S e.2.2.2)) := rfl

def finiteModes (S : Finset Site) : Sequence →L[ℝ] LatticeChart.Coord S :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun b =>
    envelope (idx i.val b) • BoundedContinuousFunction.evalCLM ℝ (idx i.val b)

def projectCoord (S : Finset Site) : Coord →L[ℝ] TorusModuli.Coord S :=
  hIn.prod ((finiteModes S).comp fIn)

def project (S : Finset Site) : State →L[ℝ] Input S :=
  height.prod (((projectCoord S).comp xIn).prod ((projectCoord S).comp pIn))

theorem project_apply (S : Finset Site) (d : State) :
    project S d = (d.1,(d.2.1.1,truncated S d.2.1.2),(d.2.2.1,truncated S d.2.2.2)) := rfl

theorem cutoff_eq (S : Finset Site) : cutoff S = (includeFinite S).comp (project S) := rfl

theorem finiteModes_toSequence (x : LatticeChart.Coord S) : finiteModes S (toSequence S x) = x := by
  funext i b
  change coefficient (toSequence S x) (idx i.val b) = _
  rw [toSequence_coeff,LatticeChart.extend_at _ _ i.property]

theorem project_include (e : Input S) : project S (includeFinite S e) = e := by
  change (e.1,(e.2.1.1,finiteModes S (toSequence S e.2.1.2)),
    (e.2.2.1,finiteModes S (toSequence S e.2.2.2))) = _
  rw [finiteModes_toSequence,finiteModes_toSequence]

theorem lift_field (y : TorusModuli.Coord S) :
    frame (liftCoord S y) = TorusModuli.field y := by
  have h := synthesis (toSequence S y.2)
  rw [toSequence_coeff] at h
  exact congrArg (fun A => uniform y.1 + A) h.finite

variable (u : Atlas s c) {e : Input S}

def Atlas.finiteH (S : Finset Site) := u.H ∘ includeFinite S

theorem Atlas.uniform_ball (e : Input S) :
    Ball s u.t (includeFinite S e) ↔ |Real.exp (-e.1)-Real.exp (-s)| < u.t ∧
      (∀ i b, |e.2.1.2 i b| < u.t * envelope (idx i.val b)) ∧
      (∀ i b, |e.2.2.2 i b| < u.t * envelope (idx i.val b)) ∧
      (∀ i, |e.2.1.1 i| < u.t) ∧ (∀ i, |e.2.2.1 i| < u.t) := by
  rw [← LatticeAtlas.toSequence_lt u.radius,← LatticeAtlas.toSequence_lt u.radius]
  exact ⟨fun h => ⟨h.scale,h.old.x,h.old.p,h.x,h.p⟩,
    fun h => ⟨⟨u.radius,h.1,h.2.1,h.2.2.1⟩,h.2.2.2.1,h.2.2.2.2⟩⟩

theorem Atlas.finite_charge (h : Ball s u.t (includeFinite S e)) :
    u.charge (includeFinite S e) = TorusModuli.moment e := by
  funext j
  rw [Atlas.charge,u.X_eq h,u.K_eq h]
  change avg (LatticeLift.flux (frame (liftCoord S e.2.1)) (frame (liftCoord S e.2.2)) j) = _
  rw [lift_field,lift_field]
  exact TorusModuli.field_flux _ _ _

theorem Atlas.finite_vacuum (h : Ball s u.t (includeFinite S e)) :
    LatticeExact.Vacuum c (u.z (includeFinite S e)) (u.W (includeFinite S e)) ↔
      TorusModuli.moment e = 0 := by
  rw [u.vacuum_iff h,u.finite_charge h]

#print axioms project_include
#print axioms Atlas.uniform_ball
#print axioms Atlas.finite_vacuum
end ADM.Quantum.TorusAtlas
