import TorusOrbitEnergyStaticResidual

/-! # The static relative energy with a summable positive mass penalty -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}

def staticBase (e : Hom) (r : ℝ) := staticState r e

theorem Margin.center (M : Margin u a e) : Center s a (staticBase e) := by
  refine ⟨fun r _ => ?_,fun _ _ => rfl,fun t ht => ?_⟩
  · exact weaken.contDiff.contDiffAt.comp r
      (show ContDiffAt ℝ 2 (staticBase e) r from contDiffAt_id.prodMk contDiffAt_const)
  · rw [domain_iff]
    simp only [staticBase,staticState,Prod.fst_zero,Prod.snd_zero,norm_zero]
    exact ⟨ht,⟨by linarith [M.small,M.pos],M.pos.le⟩,M.pos.le,M.pos.le⟩

def thin : Coord →L[ℝ] Coord := weakCoord.comp weakCoord

def softMass (x : Coord) := physicalMass (thin x)

theorem softMass_smooth : ContDiff ℝ 2 softMass := physicalMass_smooth.comp thin.contDiff

theorem softMass_weak (x : Coord) : softMass (weakCoord x) = modalMass (thin x) := rfl

def staticEnergy (u : Atlas s c) (e : Hom) (y : ChartState) : ℝ :=
  quadratic u (-c/2) (staticBase e) softMass y + softMass y.2.2

def Estatic (u : Atlas s c) (e : Hom) (d : ChartState) := staticEnergy u e (weaken d)

theorem static_smooth (M : Margin u a e) (hy : y ∈ compactSet s a) :
    ContDiffAt ℝ 2 (staticEnergy u e) y :=
  (M.center.test_smooth M.window softMass_smooth _ hy).add
    (softMass_smooth.contDiffAt.comp y contDiffAt_snd.snd)

theorem static_displace (e : Hom) (d : ChartState) :
    d - staticBase e d.1 = perturb e d := by
  exact Prod.ext (sub_self _) (Prod.ext rfl (sub_zero _))

theorem static_linear (M : Margin u a e) (ht : |d.1-s| ≤ a) :
    linearTerm u (staticBase e d.1) d = (-4/c) • staticA u e d := by
  have ha : ContDiffAt ℝ 2 u.H (staticBase e d.1) :=
    (u.analytic_H (M.center_inside ht)).contDiffAt
  have hb : DifferentiableAt ℝ (fderiv ℝ u.H) (staticBase e d.1) :=
    (ha.fderiv_right (m:=1) le_rfl).differentiableAt le_rfl
  rw [linearTerm,static_displace]
  change fderiv ℝ ((-4/c:ℝ) • fderiv ℝ u.H) (staticBase e d.1) (perturb e d) = _
  exact congrArg (fun m : ChartState →L[ℝ] Differential => m (perturb e d))
    (fderiv_const_smul (𝕜:=ℝ) (f:=fderiv ℝ u.H) (x:=staticBase e d.1) hb (-4/c:ℝ))

theorem static_formula (M : Margin u a e) (hd : d ∈ domain s a) :
    Estatic u e d = staticHessian u e d.1 (perturb e d).2.1 d.2.2 +
      modalMass (thin (perturb e d).2.1) + modalMass (thin d.2.2) := by
  rw [Estatic,staticEnergy,M.center.test_value M.window _ _ hd,static_linear M (domain_iff.mp hd).1,
    static_displace,ContinuousLinearMap.smul_apply,smul_eq_mul,← mul_assoc,
    show (-c/2/2)*(-4/c)=1 by field_simp [u.branch]; ring,one_mul]
  rfl

theorem static_origin (M : Margin u a e) (hr : |r-s| ≤ a) :
    Estatic u e (staticState r e) = 0 := by
  have he : softMass 0 = 0 := by
    rw [softMass,map_zero,physicalMass]
    simp
  rw [Estatic,staticEnergy,show staticState r e = staticBase e r from rfl,
    M.center.test_zero he u _ hr]
  change 0 + softMass (weakCoord 0) = 0
  rw [map_zero,he,zero_add]

#print axioms static_smooth
#print axioms static_linear
#print axioms static_formula
#print axioms static_origin
end ADM.Quantum.Osgood
