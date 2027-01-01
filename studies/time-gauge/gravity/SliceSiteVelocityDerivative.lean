import SliceSiteVelocityScale

/-! Norm derivative of the raw, evolved spatial field on its clock interval. -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (Point axis eval)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels time time_eq time_mem data_mem)
open Sharp.Free.Clock (point)
open AntiWick (character turn)
open AntiWick.Infinite (AllMode AllOcc neutral component momentum Space End operator operator_inner operator_norm operator_selfAdjoint analyze analyze_sum mode law law_integral_turn)
open TorusUnitary (Path)
open Osgood (Detector TimeContinuous clockK clock_regular atPlanck)
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000
variable {s c a : ℝ} {u : Atlas s c}

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ)

/-- The two summands are the transport and the explicit scale derivative.
The latter differentiates the symbol itself at fixed Fock coordinates. -/
def siteVelocity (t : ℝ) (x : X) (i k : I) : Space →L[ℂ] Space :=
  velocity (pathFull β ρ w h) h (pointFull β ρ w h t x i k) t +
    (2:ℝ) • evolvedFull β ρ w h t x i k

theorem evolvedFull_interior {r t : ℝ} (hr : |r| ≤ a) (ht : |t| ≤ a) (x : X) (i k : I) :
    evolvedFull β ρ w h r x i k =
      Real.exp (2 * (r-t)) • view (pathFull β ρ w h) h (pointFull β ρ w h t x i k) r := by
  rw [evolvedFull,pointFull_interior β ρ w h hr ht]
  simp only [view,mul_smul_comm,smul_mul_assoc]

theorem evolvedFull_derivWithin {t : ℝ} (ht : |t| ≤ a) (x : X) (i k : I) :
    HasDerivWithinAt (fun r => evolvedFull β ρ w h r x i k)
      (siteVelocity β ρ w h t x i k) (Icc (-a) a) t := by
  have he : HasDerivAt (fun r => Real.exp (2 * (r-t))) 2 t := by
    simpa using (((hasDerivAt_id' t).sub_const t).const_mul (2:ℝ)).exp
  have hd := he.fun_smul (view_deriv (pathFull β ρ w h) h (pointFull β ρ w h t x i k) t)
  rw [sub_self,mul_zero,Real.exp_zero,one_smul] at hd
  exact hd.hasDerivWithinAt.congr
    (fun r hr => evolvedFull_interior β ρ w h (abs_le.mpr hr) ht x i k)
    (evolvedFull_interior β ρ w h ht ht x i k)

theorem evolvedFull_deriv {t : ℝ} (ht : |t| < a) (x : X) (i k : I) :
    HasDerivAt (fun r => evolvedFull β ρ w h r x i k) (siteVelocity β ρ w h t x i k) t :=
  (evolvedFull_derivWithin β ρ w h ht.le x i k).hasDerivAt
    (Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)

theorem siteVelocity_covariant (t : ℝ) (d x : X) (i k : I) (v : Space) :
    T d (siteVelocity β ρ w h t x i k v) =
      siteVelocity β ρ w h t (d+x) i k (T d v) := by
  have hT (y : Space) : T d ((pathFull β ρ w h).H t y) = (pathFull β ρ w h).H t (T d y) :=
    T_probe d (clockK (atPlanck β h) ρ w t) y
  simp only [siteVelocity,velocity,view,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    map_add,map_sub,← Complex.coe_smul,map_smul,T_pathFull,pointFull_covariant,
    evolvedFull_covariant,hT]

#print axioms evolvedFull_interior
#print axioms evolvedFull_derivWithin
#print axioms evolvedFull_deriv
#print axioms siteVelocity_covariant
end ADM.Slice.NeutralPoint
