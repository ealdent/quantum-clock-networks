import TorusResponsePressure

/-! # Canonical field with both homogeneous shear and oscillatory modes -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Response
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site}

open LatticeChart (unitCoord)

def xIn : Coord S →L[ℝ] Input S := (0 : Coord S →L[ℝ] ℝ).prod
  ((ContinuousLinearMap.id ℝ (Coord S)).prod 0)

def pIn : Coord S →L[ℝ] Input S := (0 : Coord S →L[ℝ] ℝ).prod
  ((0 : Coord S →L[ℝ] Coord S).prod (ContinuousLinearMap.id ℝ (Coord S)))

/-- The vector of components of a covector, in the orthonormal ADM basis. -/
def components (D : Coord S →L[ℝ] ℝ) : Coord S :=
  (fun i => D (Pi.single i 1,0),fun i b => D (0,unitCoord i b))

theorem components_pair (D : Coord S →L[ℝ] ℝ) (y : Coord S) :
    coordPair (components D) y = D y := by
  classical
  have he : y = (∑ i : Fin 5, y.1 i • ((Pi.single i 1,0) : Coord S)) +
      ∑ i : ↥S, ∑ b : Fin 2, y.2 i b • ((0,unitCoord i b) : Coord S) := by
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,unitCoord,Pi.single_apply,mul_ite,
      -Fin.sum_univ_two,-Finset.univ_eq_attach]
  conv_rhs => rw [he]
  rw [coordPair,LatticeChart.coordinate_sum]
  simp only [components,map_add,map_sum,map_smul,smul_eq_mul,Fin.sum_univ_two,mul_comm]

/-- Unit log-scale speed. The physical convention from `Chart.canonical`
uses κ = 1/hubble c = -4/c. -/
def canonicalField (κ : ℝ) (H : Input S → ℝ) (d : Input S) : Input S :=
  (1, components (κ • (fderiv ℝ H d).comp pIn),
      components ((-κ) • (fderiv ℝ H d).comp xIn))

theorem momentum_pair (κ : ℝ) (H : Input S → ℝ) (d : Input S) (x : Coord S) :
    coordPair (canonicalField κ H d).2.2 x = -κ * fderiv ℝ H d (0,x,0) :=
  components_pair _ _

theorem velocity_pair (κ : ℝ) (H : Input S → ℝ) (d : Input S) (p : Coord S) :
    coordPair (canonicalField κ H d).2.1 p = κ * fderiv ℝ H d (0,0,p) :=
  components_pair _ _

theorem canonicalField_pair (κ : ℝ) (H : Input S → ℝ) (d : Input S) (x p : Coord S) :
    coordPair p (canonicalField κ H d).2.1 - coordPair (canonicalField κ H d).2.2 x =
      κ * fderiv ℝ H d (0,x,p) := by
  rw [← field_pair,pair_comm,field_pair,velocity_pair,momentum_pair,
    show ((0,x,p) : Input S) = (0,x,0) + (0,0,p) by simp [Prod.mk_add_mk],map_add]
  ring

theorem canonicalField_smooth (κ : ℝ) {H : Input S → ℝ} {d : Input S}
    (hH : ContDiffAt ℝ ∞ H d) : ContDiffAt ℝ ∞ (canonicalField κ H) d := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ H) d := hH.fderiv_right (by simp)
  have e (a : ℝ) (u : Coord S →L[ℝ] Input S) :
      ContDiffAt ℝ ∞ (fun x => components (a • (fderiv ℝ H x).comp u)) d := by
    refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun _ => ?_)
      (contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ => ?_)
    · exact contDiffAt_const.mul (hD.clm_apply contDiffAt_const)
    · exact contDiffAt_const.mul (hD.clm_apply contDiffAt_const)
  exact contDiffAt_const.prodMk ((e κ pIn).prodMk (e (-κ) xIn))

#print axioms canonicalField_pair
#print axioms canonicalField_smooth
end ADM.Quantum.TorusModuli.Response
