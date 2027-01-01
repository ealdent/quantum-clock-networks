import TorusAtlasCompare

/-! # Directional tests, in both ambient and finite physical coordinates -/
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Jets.direction {K : Set E} {L : Finset Site → E →L[ℝ] E} {f : E → ℝ}
    (h : Jets K L f) {x : E} (hx : x ∈ K) (v : E) :
    Tendsto (fun S => fderiv ℝ (f ∘ L S) x v) atTop (𝓝 (fderiv ℝ f x v)) := by
  have e : Continuous (fun D : E →L[ℝ] ℝ => D v) := continuous_id.clm_apply continuous_const
  exact (e.tendsto _).comp (h.first.point hx)

theorem Jets.test {K : Set E} {L : Finset Site → E →L[ℝ] E} {f : E → ℝ}
    (h : Jets K L f) {x : E} (hx : x ∈ K)
    (hd : ∀ S, DifferentiableAt ℝ f (L S x)) (v : E) :
    Tendsto (fun S => fderiv ℝ f (L S x) (L S v)) atTop (𝓝 (fderiv ℝ f x v)) := by
  refine (h.direction hx v).congr fun S => ?_
  rw [fderiv_comp x (hd S) (L S).differentiableAt,(L S).fderiv]
  rfl

variable (u : Atlas s c)

theorem Atlas.H_test (h : Ball s u.t d) (v : State) :
    Tendsto (fun S => fderiv ℝ u.H (cutoff S d) (cutoff S v)) atTop (𝓝 (fderiv ℝ u.H d v)) :=
  (u.H_jets (isCompact_singleton (x:=d)) (by simpa)).test (Set.mem_singleton _)
    (fun S => (u.analytic_H (h.truncate S)).differentiableAt) v

theorem Atlas.finite_H_apply {S : Finset Site} {e : TorusModuli.Input S}
    (h : Ball s u.t (includeFinite S e)) (v : TorusModuli.Input S) :
    fderiv ℝ (u.finiteH S) e v = fderiv ℝ u.H (includeFinite S e) (includeFinite S v) := by
  rw [Atlas.finiteH,fderiv_comp e (u.analytic_H h).differentiableAt
    (includeFinite S).differentiableAt,(includeFinite S).fderiv]
  rfl

theorem Atlas.finite_test (h : Ball s u.t d) (v : State) :
    Tendsto (fun S => fderiv ℝ (u.finiteH S) (project S d) (project S v)) atTop
      (𝓝 (fderiv ℝ u.H d v)) :=
  (u.H_test h v).congr fun S => (u.finite_H_apply (e:=project S d) (h.truncate S) _).symm

def FieldTest (F : Mat State) (d v : State) (x y : Point) (i j : I) :=
  fderiv ℝ (read F i j) (d,x) (v,y)

theorem Atlas.fields_test (h : Ball s u.t d) (v : State) (x y : Point) (i j : I) :
    Tendsto (fun S => FieldTest u.q (cutoff S d) (cutoff S v) x y i j) atTop
      (𝓝 (FieldTest u.q d v x y i j)) ∧
    Tendsto (fun S => FieldTest u.P (cutoff S d) (cutoff S v) x y i j) atTop
      (𝓝 (FieldTest u.P d v x y i j)) ∧
    Tendsto (fun S => FieldTest (fun e => (u.W e).P) (cutoff S d) (cutoff S v) x y i j) atTop
      (𝓝 (FieldTest (fun e => (u.W e).P) d v x y i j)) := by
  have e (F : Mat State) (hf : ∀ p : State × Point, Ball s u.t p.1 →
      Jets {p} spatialCut (read F i j)) :
      Tendsto (fun S => FieldTest F (cutoff S d) (cutoff S v) x y i j) atTop
        (𝓝 (FieldTest F d v x y i j)) :=
    (hf (d,x) h).test (Set.mem_singleton _) (fun S =>
      ((hf (cutoff S d,x) (h.truncate S)).analytic _ (Set.mem_singleton _)).differentiableAt) (v,y)
  exact ⟨e u.q fun p hp => u.q_jets isCompact_singleton (by simpa) i j,
    e u.P fun p hp => u.P_jets isCompact_singleton (by simpa) i j,
    e _ fun p hp => u.W_jets isCompact_singleton (by simpa) i j⟩

#print axioms Atlas.finite_test
#print axioms Atlas.fields_test
end ADM.Quantum.TorusAtlas
