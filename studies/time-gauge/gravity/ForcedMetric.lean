import ForcedBase
import ForcedMetricAlgebra

/-!
# Kinetic contraction of two densitized inverse metric components

The two fixed spatial weights and the lapse are independent. All
identities hold before imposing any constraints on the configuration.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 850000

def smearedEntry (f : R) (i j : I) : L := region.constant f * (metric.v * metric.b i j)

/-- Differentiate the inverse using the actual metric prolongation. -/
theorem inverse_velocity (z : Q) (u : Fields J) (i j : I) :
    region.velocity z (metric.b i j) u =
      -(both (g z).b (unpack (project region.flip u)).1 i j) := by
  have hb := (region.prolong z u).inverse_j metric (g z)
    (metric_prolongation z u) (read_b z)
  exact congrArg Prod.snd (congrFun (congrFun hb i) j)

theorem entry_mom (z : Q) (f : R) (i j : I) :
    region.mom z (smearedEntry f i j) = pack (f • (inverseP (g z) i j, (0:R))) := by
  apply mom_of_symmetric
  · intro a b
    simp only [Prod.smul_fst,Pi.smul_apply,inverseP_sym (g z) i j a b]
  intro u hu
  rw [smearedEntry,Region.velocity_mul,Region.velocity_const,Region.read_const,
    zero_mul,zero_add,Region.velocity_mul,read_b,read_v,velocity_v,inverse_velocity,
    project_pack _ hu,unpack_pack,Symbol.test,Symbol.contract_swap,Symbol.contract_mul,
    Symbol.contract_swap,Symbol.contract,zero_mul,add_zero,inverseP_pair _ _ _ hu]
  rfl

private theorem read_sub (z : Q) (a b : L) :
    region.read z (a-b) = region.read z a - region.read z b := by
  rw [eq_sub_iff_add_eq,← map_add,show a-b+b = a by ring]

/-- Full mixed contraction, with the symmetric selector convention. -/
theorem gamma_entry (N f h : R) (i j k l : I) :
    pairAt N (ofLabel (smearedEntry f i j)) (ofLabel (smearedEntry h k l)) =
      ofLabel (smearedVolume (N*f*h) *
        ((1/2:ℝ) • (metric.b k i * metric.b l j + metric.b k j * metric.b l i) -
          (3/8:ℝ) • (metric.b i j * metric.b k l))) := by
  apply Subtype.ext
  funext z
  rw [pairAt_eval,momentumAt_label,momentumAt_label,ofLabel_eval]
  change pairing (region.mom z (smearedEntry f i j))
    ((kernel N).A z (region.mom z (smearedEntry h k l))) = avg (region.read z _)
  rw [kernel_pairing,entry_mom,entry_mom,unpack_pack,unpack_pack,Symbol.test,
    Symbol.A_smul,Symbol.contract_mul,Symbol.contract_swap,Symbol.contract_mul,
    Symbol.contract_swap,inverseP_contract]
  apply congrArg avg
  apply eval_ext
  intro x
  simp only [smearedVolume,map_mul,read_sub,map_sub,map_smul,map_add,map_pow,smul_eq_mul,
    Region.read_const,read_b,read_v]
  rw [show eval x (half R) = 1 / 2 from rfl]
  ring

theorem gamma_diag_smeared (N f h : R) (i : I) :
    pairAt N (ofLabel (smearedEntry f i i)) (ofLabel (smearedEntry h i i)) =
      (5/8:ℝ) • ofLabel (region.constant (N*f*h) * diagSq i) := by
  rw [gamma_entry,← map_smul]
  apply congrArg ofLabel
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  simp only [smearedVolume,diagSq,map_mul,read_sub,map_sub,map_smul,map_add,map_pow,smul_eq_mul]
  ring

theorem gamma_diag_lapse (N : R) (i : I) :
    pairAt N (ofLabel (diagInv i)) (ofLabel (diagInv i)) =
      (5/8:ℝ) • ofLabel (region.constant N * diagSq i) := by
  simpa only [smearedEntry,diagInv,map_one,one_mul,mul_one] using gamma_diag_smeared N 1 1 i

theorem gamma_diag (i : I) :
    pairAt 1 (ofLabel (diagInv i)) (ofLabel (diagInv i)) = (5/8:ℝ) • ofLabel (diagSq i) := by
  simpa only [map_one,one_mul] using gamma_diag_lapse 1 i

#print axioms inverse_velocity
#print axioms entry_mom
#print axioms gamma_entry
#print axioms gamma_diag_smeared
#print axioms gamma_diag_lapse
#print axioms gamma_diag
end ADM.Quantum.Forced
