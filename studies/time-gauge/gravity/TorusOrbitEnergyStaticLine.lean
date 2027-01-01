import TorusOrbitEnergyStaticForce

/-! # Linearization along the anisotropic homotopy -/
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
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}
open LatticeChart (scalarEq vectorEq)
open LatticeLift (kin flux pair_rate flux_left flux_scale_right)
open TorusMetric (normal bend drift)

def perturb (e : Hom) (d : ChartState) : ChartState := (0,d.2.1-(e,0),d.2.2)
def staticA (u : Atlas s c) (e : Hom) (d : ChartState) : Differential :=
  fderiv ℝ (fderiv ℝ u.H) (staticState d.1 e) (perturb e d)
def staticError (u : Atlas s c) (e : Hom) (d : ChartState) : Differential :=
  clockJet u d - (-4/c) • staticA u e d

theorem static_line (d : ChartState) (e : Hom) (t : ℝ) :
    offset e (ttRay t (retreat e d)) = staticState d.1 e + t • perturb e d := by
  have h (v : Coord) : (2:ℝ) • t • (1/2:ℝ) • v = t • v := by
    rw [smul_comm (2:ℝ) t,smul_smul (2:ℝ),show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  simp only [offset,ttRay,retreat,staticState,perturb,h]
  apply Prod.ext
  · simp
  exact Prod.ext rfl (by simp)

theorem retreat_size (e : Hom) (d : ChartState) :
    sizeTT (retreat e d) = (1/2) * sizeTT (perturb e d) := by
  rw [← size_scale (by norm_num : (0:ℝ) ≤ 1/2)]
  rfl

theorem Margin.center_inside (M : Margin u a e) (hr : |r-s| ≤ a) :
    Ball s u.t (staticState r e) := by
  apply M.window.inside
  rw [domain_iff]
  simp only [staticState,Prod.fst_zero,Prod.snd_zero,norm_zero]
  exact ⟨hr,⟨by linarith [M.small,M.pos],M.pos.le⟩,M.pos.le,M.pos.le⟩

theorem static_tested (M : Margin u a e) (hd : d ∈ domain s a) (v : ChartState) :
    HasDerivAt (fun t => fderiv ℝ u.H (offset e (ttRay t (retreat e d))) v)
      (staticA u e d v) 0 := by
  have h : ContDiffAt ℝ 2 u.H (staticState d.1 e) :=
    (u.analytic_H (M.center_inside (domain_iff.mp hd).1)).contDiffAt
  have hs := (h.fderiv_right (m:=1) le_rfl).differentiableAt le_rfl
  have hr : HasDerivAt (fun t : ℝ => staticState d.1 e + t • perturb e d) (perturb e d) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (perturb e d)).const_add (staticState d.1 e)
  have hh := hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr (by simp)
  simpa only [Function.comp_def,map_zero,add_zero,static_line,staticA] using
    hh.clm_apply (hasDerivAt_const (0:ℝ) v)

theorem static_speed_linear (M : Margin u a e) (hd : d ∈ domain s a) (v : Coord) :
    HasDerivAt (fun t => u.velocity (offset e (ttRay t (retreat e d))) v)
      ((-4/c)*staticA u e d (0,0,v)) 0 :=
  (static_tested M hd (0,0,v)).const_mul _

theorem static_force_linear (M : Margin u a e) (hd : d ∈ domain s a) (v : Coord) :
    HasDerivAt (fun t => u.force (offset e (ttRay t (retreat e d))) v)
      (-(-4/c)*staticA u e d (0,v,0)) 0 :=
  (static_tested M hd (0,v,0)).const_mul _

#print axioms static_line
#print axioms static_tested
#print axioms static_speed_linear
#print axioms static_force_linear
end ADM.Quantum.Osgood
