import TwoPhysical
import ReciprocalFloor

/-! # A positive-metric obstruction using only the inverse and direct half-densities -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
open Half (factor)
open Reciprocal
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable {u : Interaction} (r : Independent u)
theorem direct_density : Half.DensityFactor halfDensity (-(1/2)) := by
  rw [← Half.factor_volume,show -(1/2:ℝ) = 1/2 + (-1) by ring]
  exact Half.factor_density.mul Half.volume_density

theorem inverse_admitted (u : Interaction) (f : R) : Admits u (smear factor f) :=
  low _ ⟨_,by norm_num,((Half.pure_const f).mul Half.pure_factor).toEigen⟩

theorem direct_admitted (u : Interaction) (f : R) : Admits u (smear halfDensity f) := by
  change Admits u (smearedHalf f)
  rw [← bare_eq]
  exact geometry u f

theorem order_probe (u : Interaction) (f : R) :
    probe factor halfDensity f ∈ domain (Admits u) :=
  (domain _).sub_mem (atom_mem (inverse_admitted u f)) (atom_mem (direct_admitted u f))

theorem gap_mem (u : Interaction) : gap factor halfDensity ∈ domain (Admits u) := by
  have ha := inverse_admitted u 1
  have hb := direct_admitted u 1
  rw [smear,map_one,one_mul] at ha hb
  exact (domain _).sub_mem ((domain _).add_mem (atom_mem ha) (atom_mem hb))
    ((domain _).smul_mem _ (seed_mem _))

theorem gap_value {E : Type*} [AddCommGroup E] [Module ℂ E] (J : Test u →ₗ[ℂ] E)
    (hs : Spatial r J) :
    J ⟨gap factor halfDensity,gap_mem u⟩ = - (2:ℂ) • J (start _) := by
  obtain ⟨K,hK⟩ := J.exists_extend
  have e (q : Test u) : K q.val = J q := LinearMap.congr_fun hK q
  have v (X : Vec R) (f : R) : K (D X (probe factor halfDensity f)) = 0 := by
    exact (e (spatialOp r X ⟨_,order_probe u f⟩)).trans (hs X _)
  have d : K (difference factor halfDensity) = 0 := by
    rw [difference,map_sub,v,v,sub_zero]
  rw [paired_shift Half.factor_density direct_density,map_smul] at d
  have h : K (atom factor + atom halfDensity) = 0 :=
    (smul_eq_zero.mp d).resolve_left (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (by norm_num))
  rw [← e,← e]
  change K (gap factor halfDensity) = - (2:ℂ) • K seed
  rw [gap,map_sub,h,zero_sub,map_smul,neg_smul]

theorem order_zero {ℓ : Test u →ₗ[ℂ] ℂ} (hs : Spatial r ℓ) (ho : OrderPositive ℓ) :
    ℓ = 0 := by
  obtain ⟨a,ha,ea⟩ := ho ⟨_,gap_mem u⟩ (gap_pos Half.factor_pos Half.factor_half)
  obtain ⟨b,hb,eb⟩ := ho.squares (OrderTest.unit _)
  rw [OrderTest.square,OrderTest.unit_left] at eb
  change ℓ (start _) = _ at eb
  rw [gap_value r ℓ hs,eb,smul_eq_mul] at ea
  have e := congrArg Complex.re ea
  norm_num at e
  apply ho.squares.unit_zero
  change ℓ (start _) = _
  rw [eb,show b = 0 by linarith,Complex.ofReal_zero]

#print axioms direct_density
#print axioms order_probe
#print axioms gap_mem
#print axioms gap_value
#print axioms order_zero
end ADM.Quantum.Two
