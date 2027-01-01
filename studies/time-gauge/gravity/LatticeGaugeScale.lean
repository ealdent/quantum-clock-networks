import LatticeGaugePath

/-! # Unit clock speed costs no generality for a moving slice -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


open LatticeShear
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)
variable {p : Coord S} {N : R} {X : Vec R} {v : Input S}

theorem strain_scale (a : ℝ) (X : Vec R) : strain (a • X) = a • strain X := by
  funext i j
  simp only [strain_entry,Pi.smul_apply,Derivation.map_smul,smul_add]

theorem rate_scale (h : Inside 0 u.t ((0,0,p) : Input S)) (N : R) (X : Vec R) (a : ℝ) :
    qdot u (0,0,p) (a • N) (a • X) = a • qdot u (0,0,p) N X := by
  rw [flat_rate u h,flat_rate u h,strain_scale,smul_add,smul_assoc]

theorem tangent_scale (d v : Input S) (a : ℝ) :
    u.tangent d (a • v) = a • u.tangent d v := by
  simp only [LatticeChart.Chart.tangent,Prod.smul_snd,Prod.smul_fst,field_scale,
    smul_add,smul_smul,smul_eq_mul]
  rw [mul_comm _ a,← mul_assoc, mul_comm 2 a, mul_assoc]

theorem normalize (h : Inside 0 u.t ((0,0,p) : Input S)) (hv : v.1 ≠ 0)
    (he : qdot u (0,0,p) N X = u.tangent (0,0,p) v) :
    Matches u p (v.1⁻¹ • N) (v.1⁻¹ • X) := by
  refine ⟨v.1⁻¹ • v,inv_mul_cancel₀ hv,?_⟩
  rw [rate_scale u h,he,tangent_scale]

theorem response_scale (i : ↥S) (b : Fin 2) {t : ℝ}
    (h : Inside 0 u.t ((0,0,t • unitCoord i b) : Input S))
    (N : R) (X : Vec R) (a : ℝ) :
    response u i.val.1.val (unitCoord i b) t (a • N) (a • X) =
      a * response u i.val.1.val (unitCoord i b) t N X := by
  have h₀ := response_eq u (TensorForm.forward_ne i.val.1.property) (unit_planar i b) h
  rw [h₀,h₀,smul_mul_assoc,map_smul,smul_eq_mul]
  ring

#print axioms normalize
#print axioms response_scale

end ADM.Quantum.LatticeGauge
