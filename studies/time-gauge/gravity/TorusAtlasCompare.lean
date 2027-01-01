import TorusAtlasFinite
import TorusAtlasJets

/-! # Agreement on overlapping charts, including the finite-dimensional equations -/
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

open TorusModuli (Inside Input)
variable {S : Finset Site} (u : Atlas s c) (w : Atlas t c)
  (v : TorusModuli.Chart S t c) {e : Input S}

theorem Atlas.agree (hu : Ball s u.t d) (hw : Ball t w.t d) :
    u.z d = w.z d ∧ u.P d = w.P d ∧ u.Z d = w.Z d ∧ u.H d = w.H d := by
  have hx := (u.X_eq hu).trans (w.X_eq hw).symm
  have hp := (u.K_eq hu).trans (w.K_eq hw).symm
  have hq : u.core d = w.core d := by
    apply Subtype.ext
    rw [← data_eq (u.core d),← data_eq (w.core d),u.phi,w.phi,u.metric,w.metric,hx]
  have hz : u.Z d = w.Z d := by
    refine u.bounds.compare w.bounds u.regular w.regular u.solves w.solves
      (s := param s u.t (weaken d)) (t := param t w.t (weaken d)) hq ?_ ?_
    · rw [hu.relaxed.amount,hw.relaxed.amount]
    · rw [hu.relaxed.momentum,hw.relaxed.momentum]
      exact congrArg (Real.exp (-(2*d.1)) • ·) hp
  have a : u.z d = w.z d := by rw [Atlas.z,Atlas.z,hq]
  have b : u.P d = w.P d := by rw [Atlas.P,Atlas.P,hp,hz]
  exact ⟨a,b,hz,by rw [u.scale_law,w.scale_law,Atlas.scaleMomentum,Atlas.scaleMomentum,
    b,Atlas.q,Atlas.q,a]⟩

theorem Atlas.restriction (hu : Ball s u.t (includeFinite S e)) (hv : Inside t v.t e) :
    u.z (includeFinite S e) = v.z e ∧ u.P (includeFinite S e) = v.P e ∧
      u.Z (includeFinite S e) = v.Z e ∧ u.finiteH S e = v.H e := by
  let y := includeFinite S e
  have hx : u.X y = TorusModuli.field e.2.1 := (u.X_eq hu).trans (lift_field e.2.1)
  have hp : u.K y = TorusModuli.field e.2.2 := (u.K_eq hu).trans (lift_field e.2.2)
  have hq : u.core y = v.core e := by
    apply Subtype.ext
    rw [← data_eq (u.core y),← data_eq (v.core e),u.phi,v.phi,u.metric,v.metric hv,hx]
  have hz : u.Z y = v.Z e := by
    refine u.bounds.compare (Patch.of_window v.bounds) u.regular v.regular u.solves v.solves
      (s := param s u.t (weaken y)) (t := TorusModuli.bind t v.t e) hq ?_ ?_
    · exact (hu.relaxed.amount c).trans (hv.amount c).symm
    · rw [hv.prepare]
      exact (hu.relaxed.momentum u.k).trans (congrArg (Real.exp (-(2*e.1)) • ·) hp)
  have a : u.z y = v.z e := by rw [Atlas.z,TorusModuli.Chart.z,hq]; rfl
  have b : u.P y = v.P e := by rw [Atlas.P,TorusModuli.Chart.P,hp,hz]; rfl
  refine ⟨a,b,hz,?_⟩
  change u.H y = _
  rw [u.scale_law,v.coefficient hv,Atlas.scaleMomentum,TorusModuli.Chart.scaleMomentum,
    b,Atlas.q,TorusModuli.Chart.q,a]

theorem Atlas.finite_derivative (hu : Ball s u.t (includeFinite S e)) (hv : Inside t v.t e) :
    fderiv ℝ (u.finiteH S) e = fderiv ℝ v.H e := by
  refine Filter.EventuallyEq.fderiv_eq (𝕜:=ℝ) ?_
  filter_upwards [((includeFinite S).continuous.tendsto e).eventually hu.nhds,hv.nhds] with y hy hz
  exact (u.restriction v hy hz).2.2.2

#print axioms Atlas.agree
#print axioms Atlas.restriction
#print axioms Atlas.finite_derivative
end ADM.Quantum.TorusAtlas
