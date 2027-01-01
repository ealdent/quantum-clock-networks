import OscillatorApproxQuadratic

/-! # The total number controls distance from the vacuum line -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- The orthogonal component outside the vacuum line. -/
def excess (v : Space) : Space := v - ⟪embed 1,v⟫_ℂ • embed 1

theorem continuous_excess : Continuous excess :=
  continuous_id.sub ((continuous_const.inner (𝕜 := ℂ) continuous_id).smul continuous_const)

theorem excess_zero (v : Space) : excess v = 0 ↔ ∃ z : ℂ, v = z • embed 1 := by
  rw [excess,sub_eq_zero]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨z,rfl⟩
  rw [inner_smul_right,embed_inner,form_one,mul_one]

private theorem unit_gap (p : P) (hp : form 1 p = 0) :
    (form p p).re ≤ (form p (number 1 p)).re := by
  obtain ⟨m,x,hx,rfl⟩ := decompose p
  have z : number 1 (x 0) = 0 := by rw [(hx _).eigen,Nat.cast_zero,zero_smul]
  obtain ⟨b,eb⟩ := ground_kernel z
  have b0 : x 0 = b • (1:P) := by rw [eb,←lit_mul,mul_one]
  rw [number_expectation hx,map_sum (form _),Complex.re_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases h : i = 0
  · subst i
    have hq := layer_coefficient hx hi
    rw [←hq,b0,map_smul,←form_conj,hp,map_zero]
    simp
  rw [layer_coefficient hx hi]
  have a : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
  exact le_mul_of_one_le_left (form_nonneg _) a

theorem total_gap (p : P) : ‖excess (embed p)‖ ^ 2 ≤ (form p (number 1 p)).re := by
  let q := p - form 1 p • (1:P)
  have a : form 1 q = 0 := by
    unfold q
    rw [map_sub,map_smul,form_one,smul_eq_mul,mul_one,sub_self]
  have b : number 1 q = number 1 p := by
    unfold q
    rw [map_sub,map_smul,number_one,smul_zero,sub_zero]
  have d : form q (number 1 q) = form p (number 1 p) := by
    rw [b]
    unfold q
    rw [map_sub form,LinearMap.sub_apply,map_smulₛₗ form,LinearMap.smul_apply,
      ←number_symmetric 1 1 p,number_one,map_zero,LinearMap.zero_apply,smul_zero,sub_zero]
  have e : excess (embed p) = embed q := by simp only [excess,embed_inner,q,map_sub,map_smul]
  rw [e,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),embed_inner,←d]
  exact unit_gap q a

#print axioms continuous_excess
#print axioms excess_zero
#print axioms total_gap
end ADM.Quantum.HalfFock.Oscillator.Approx
