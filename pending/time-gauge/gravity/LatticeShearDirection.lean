import LatticeShearFlat

/-! # A trace-free shear along an arbitrary lattice direction -/
noncomputable section
namespace ADM.Quantum.LatticeShear
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open LatticeChart
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)


def longitudinal (k : Lattice) : Tensor R := fun i j => ((k i:ℝ)*(k j:ℝ)) • (1:R)
def shear (k : Lattice) : Tensor R := delta - (3 / freqSq k) • longitudinal k
def along (k : Lattice) (P : Tensor R) (j : I) : R := ∑ i, (k i:ℝ) • P i j

def Planar (k : Lattice) (p : Coord S) : Prop :=
  (∀ j, along k (field p) j = 0) ∧
  (∀ v : Point, phase k v = 0 → shifted v (field p) = field p)

theorem shear_probe {k : Lattice} (hk : k ≠ 0) : Probe (shear k) := by
  constructor
  · intro i j
    simp only [shear,Pi.sub_apply,Pi.smul_apply,longitudinal,delta,mul_comm (k i:ℝ),eq_comm]
  · have hL : pair delta (longitudinal k) = freqSq k • (1:R) := by
      rw [pair_delta,diag,LatticeTT.freqSq]
      simp only [longitudinal,sq,Finset.sum_smul]
    rw [shear,pair_sub,pair_rate,hL,smul_smul,div_mul_cancel₀ _
      (LatticeTT.freqSq_pos hk).ne',delta_trace]
    apply eval_ext
    intro x
    rw [map_sub,map_ofNat,map_smul,map_one,smul_eq_mul,mul_one,sub_self,map_zero]
  · intro i j
    apply eval_ext
    intro x
    by_cases h : i = j <;> simp [shear,delta,h,longitudinal,smul_eq_mul]

theorem pair_along (k : Lattice) (P : Tensor R) :
    pair (longitudinal k) P = ∑ j, (k j:ℝ) • along k P j := by
  unfold pair
  rw [Finset.sum_comm]
  simp only [longitudinal,smul_mul_assoc,one_mul,along,Finset.smul_sum,smul_smul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem act_along (k : Lattice) (P : Tensor R) (i j : I) :
    act (longitudinal k) P i j = (k i:ℝ) • along k P j := by
  simp only [act,longitudinal,smul_mul_assoc,one_mul,along,Finset.smul_sum,smul_smul]

theorem shear_entry (k : Lattice) (P : Tensor R) :
    pair (shear k) P = pair delta P - (3 / freqSq k) • pair (longitudinal k) P := by
  rw [shear,pair_comm,pair_sub,pair_rate,pair_comm P,pair_comm P]

variable {k : Lattice} {p : Coord S}

theorem Planar.action (h : Planar k p) : act (shear k) (field p) = field p := by
  have e : act ((3 / freqSq k) • longitudinal k) (field p) = 0 := by
    funext i j
    change (∑ l, ((3 / freqSq k) • longitudinal k i l) * field p l j) = 0
    simp only [smul_mul_assoc,← Finset.smul_sum]
    change (3 / freqSq k) • act (longitudinal k) (field p) i j = 0
    rw [act_along,h.1,smul_zero,smul_zero]
  rw [shear,sub_act,delta_act,e,sub_zero]

theorem Planar.trace (h : Planar k p) : pair (shear k) (field p) = 0 := by
  rw [shear_entry,(field_trig _).trace,pair_along]
  simp [h.1]

theorem Planar.bending (h : Planar k p) :
    LatticeShear.bending (shear k) (field p) =
      2 * pair (field p) (field p) := by
  rw [LatticeShear.bending,h.trace,mul_zero,sub_zero,pair_act_right,
    sym_transpose (field_trig p).sym,h.action]

#print axioms Planar.bending
#print axioms shear_probe
end ADM.Quantum.LatticeShear
