import ForcedLowerBase
import ForcedLowerAlgebra

/-!
# Kinetic contraction of two covariant metric entries divided by volume

The two fixed spatial weights and the lapse are independent. All
identities hold before imposing any constraints on the configuration.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 850000

def smearedLower (f : R) (i j : I) : L := region.constant f * (metric.w * metric.q i j)

theorem lower_mom (z : Q) (f : R) (i j : I) :
    region.mom z (smearedLower f i j) = pack (f • (lowerP (g z) i j, (0:R))) := by
  apply mom_of_symmetric
  · intro a b
    simp only [Prod.smul_fst,Pi.smul_apply,lowerP_sym (g z) i j a b]
  intro u hu
  rw [smearedLower,Region.velocity_mul,Region.velocity_const,Region.read_const,
    zero_mul,zero_add,Region.velocity_mul,read_q,read_w,velocity_w,velocity_q,
    project_pack _ hu,unpack_pack,Symbol.test,Symbol.contract_swap,Symbol.contract_mul,
    Symbol.contract_swap,Symbol.contract,zero_mul,add_zero,lowerP_pair _ _ _ hu]
  rfl

private theorem read_sub (z : Q) (a b : L) :
    region.read z (a-b) = region.read z a - region.read z b := by
  rw [eq_sub_iff_add_eq,← map_add,show a-b+b = a by ring]

/-- Full mixed contraction, with the symmetric selector convention. -/
theorem gamma_lower_mixed (N f h : R) (i j k l : I) :
    pairAt N (ofLabel (smearedLower f i j)) (ofLabel (smearedLower h k l)) =
      ofLabel (region.constant (N*f*h) * metric.w^3 *
        ((1/2:ℝ) • (metric.q k i * metric.q l j + metric.q k j * metric.q l i) -
          (3/8:ℝ) • (metric.q i j * metric.q k l))) := by
  apply Subtype.ext
  funext z
  rw [pairAt_eval,momentumAt_label,momentumAt_label,ofLabel_eval]
  change pairing (region.mom z (smearedLower f i j))
    ((kernel N).A z (region.mom z (smearedLower h k l))) = avg (region.read z _)
  rw [kernel_pairing,lower_mom,lower_mom,unpack_pack,unpack_pack,Symbol.test,
    Symbol.A_smul,Symbol.contract_mul,Symbol.contract_swap,Symbol.contract_mul,
    Symbol.contract_swap,lowerP_contract]
  apply congrArg avg
  apply eval_ext
  intro x
  simp only [map_mul,read_sub,map_sub,map_smul,map_add,map_pow,smul_eq_mul,
    Region.read_const,read_q,read_w]
  rw [show eval x (half R) = 1 / 2 from rfl]
  ring

theorem gamma_lower_smeared (N f h : R) (i : I) :
    pairAt N (ofLabel (smearedLower f i i)) (ofLabel (smearedLower h i i)) =
      (5/8:ℝ) • ofLabel (region.constant (N*f*h) * lowerSq i) := by
  rw [gamma_lower_mixed,← map_smul]
  apply congrArg ofLabel
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  simp only [lowerSq,map_mul,read_sub,map_sub,map_smul,map_add,map_pow,smul_eq_mul]
  ring

theorem gamma_lower_lapse (N : R) (i : I) :
    pairAt N (ofLabel (lower i)) (ofLabel (lower i)) =
      (5/8:ℝ) • ofLabel (region.constant N * lowerSq i) := by
  simpa only [smearedLower,lower,map_one,one_mul,mul_one] using gamma_lower_smeared N 1 1 i

theorem gamma_lower (i : I) :
    pairAt 1 (ofLabel (lower i)) (ofLabel (lower i)) = (5/8:ℝ) • ofLabel (lowerSq i) := by
  simpa only [map_one,one_mul] using gamma_lower_lapse 1 i

private theorem reciprocal_pos (z : Q) (x : Point) : 0 < eval x (g z).w := by
  have e := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at e
  exact pos_of_mul_pos_right (e.symm ▸ one_pos) (g_positive z x).le

private theorem diagonal_pos (i : I) (z : Q) (x : Point) :
    0 < eval x ((g z).q i i) := by
  have nz : (Pi.single i (1:ℝ) : I → ℝ) ≠ 0 := by
    intro e
    have h := congrFun e i
    simp at h
  have h := (positive_definite z x).2 _ nz
  rw [Matrix.mulVec_single_one,← Pi.single_star,star_one,single_dotProduct,one_mul] at h
  exact h

theorem lower_pos (i : I) (z : Q) : 0 < region.calculus.value z (lower i) := by
  change 0 < avg (region.read z (lower i))
  rw [read_lower]
  apply avg_pos
  intro x
  rw [map_mul]
  exact mul_pos (reciprocal_pos z x) (diagonal_pos i z x)

theorem lowerSq_pos (i : I) (z : Q) : 0 < region.calculus.value z (lowerSq i) := by
  change 0 < avg (region.read z (lowerSq i))
  rw [read_lowerSq]
  apply avg_pos
  intro x
  rw [map_mul,map_pow,map_pow]
  exact mul_pos (pow_pos (reciprocal_pos z x) _) (pow_pos (diagonal_pos i z x) _)

theorem gamma_lower_pos (i : I) (z : Q) :
    0 < region.calculus.value z (γ 1 (lower i) (lower i)) := by
  have e := gamma_lower i
  rw [pairAt_label,← map_smul] at e
  rw [(ofLabel_eq _ _).mp e z,value_smul]
  exact mul_pos (by norm_num) (lowerSq_pos i z)

#print axioms lower_pos
#print axioms lowerSq_pos
#print axioms gamma_lower_pos
#print axioms lower_mom
#print axioms gamma_lower_mixed
#print axioms gamma_lower_smeared
#print axioms gamma_lower_lapse
#print axioms gamma_lower
end ADM.Quantum.Forced
