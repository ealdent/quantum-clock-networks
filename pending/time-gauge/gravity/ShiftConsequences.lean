import ShiftHilbert

/-! # Consequences for actual geometry, all low labels and reciprocal pairs -/
noncomputable section
namespace ADM.Quantum.ShiftBound
open TorusSpace Wheeler HJ Filter Half Weight
open Shear (Frequencies gain)
open scoped Topology ContDiff
open Weight.OrderTest MeasureTheory
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

variable {G : L → Prop} (hG : ∀ {a}, Low a → G a)
  {ℓ : domain G →ₗ[ℂ] ℂ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : domain G →ₗ[ℂ] H}

theorem weak_iff (ho : OrderPositive ℓ) (hj : Realizes ℓ J) :
    Weak (inverse_observed hG) ℓ J 1 ↔ ℓ (label (hG InverseNull.inverse_low)) = 0 := by
  constructor
  · intro h
    exact inverse_zero ℓ hG ho (finite_cost _ ℓ J hj h)
  · intro e h
    refine ⟨0,fun n f _ => ?_⟩
    have hp : Pure metric.w (-3/2) := by
      rw [pure_iff]
      intro z u
      rw [inverse_rate,mul_smul_comm,map_smul,smul_eq_mul]
    have hv (y : R) : ℓ (readout (inverse_observed hG) y) = 0 :=
      InverseNull.low_zero ho hG e ⟨-3/2,by norm_num,hp y⟩
    rw [inner_zero_left,inner_zero_right,hv,mul_zero,sub_zero]

theorem corrected_ideal (ho : OrderPositive ℓ) (g : Gram ℓ J)
    (hc : Corrected J) : InverseNull.ideal hG ≤ LinearMap.ker ℓ :=
  low_ideal ℓ hG ho (finite_cost _ ℓ J (Gram.realizes _ _ g)
    (corrected_weak _ ℓ J reciprocal_density g hc))

theorem reciprocal {A B : L} (hp : DensityPositive A) (hab : A*B = 1) (z : Q) :
    1 ≤ region.calculus.value z A * region.calculus.value z B := by
  let a := region.read z A
  let b := region.read z B
  have e : a*b = 1 := by rw [← map_mul (region.read z),hab,map_one]
  have ha : 0 < avg a := avg_pos _ (hp z)
  have ht : 0 ≤ avg (a - (2*avg a) • (1:R) + (avg a)^2 • b) := by
    apply KernelTrace.mean_nonneg
    intro x
    have he := congrArg (eval x) e
    rw [map_mul,map_one] at he
    simp only [map_add,map_sub,map_smul,smul_eq_mul,map_one,mul_one]
    apply nonneg_of_mul_nonneg_right _ (show 0 < eval x a from hp z x)
    calc
      _ = (eval x a - avg a)^2 := by linear_combination (avg a)^2 * he
      _ ≥ _ := sq_nonneg _
  rw [map_add,map_sub,map_smul,map_smul,avg_one,smul_eq_mul,smul_eq_mul,mul_one] at ht
  change 1 ≤ avg a * avg b
  apply le_of_mul_le_mul_left _ ha
  linarith

theorem no_pair {A B : L} (ha : Low A) (hp : DensityPositive A)
    (hab : A*B = 1) (hb : G B) (ho : OrderPositive ℓ) (hj : Realizes ℓ J)
    (hw : Weak (inverse_observed hG) ℓ J 1) : ℓ = 0 := by
  have h := (weak_iff hG ho hj).mp hw
  have e := InverseNull.times_zero ho hG h ha (label hb)
  have d : Pointwise (times (label (hG ha)) (label hb) - unit G) := by
    intro z
    refine ⟨_,sub_nonneg.mpr (reciprocal hp hab z),?_⟩
    rw [Submodule.coe_sub,Submodule.coe_sub,Pi.sub_apply,times_val,unit_val,
      label_val,label_val,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
  obtain ⟨x,hx,ex⟩ := ho _ d
  obtain ⟨y,hy,ey⟩ := ho (unit G) (fun z => ⟨1,zero_le_one,by rw [unit_val,Complex.ofReal_one]⟩)
  rw [map_sub ℓ,e,zero_sub,ey,← Complex.ofReal_neg,Complex.ofReal_inj] at ex
  exact ho.squares.unit_zero (by rw [ey,show y = 0 by linarith,Complex.ofReal_zero])

include hG in
theorem half_geometry (hb : G halfDensity) (ho : OrderPositive ℓ) (g : Gram ℓ J)
    (hc : Corrected J) : ℓ = 0 :=
  no_pair hG ⟨-3/4,by norm_num,pure_factor.toEigen⟩ factor_pos factor_half hb ho
    (Gram.realizes _ _ g) (corrected_weak _ ℓ J reciprocal_density g hc)

include hG in
theorem full_volume (hb : G metric.v) (ho : OrderPositive ℓ) (g : Gram ℓ J)
    (hc : Corrected J) : ℓ = 0 :=
  no_pair hG InverseNull.inverse_low inverse_pos ((mul_comm _ _).trans metric.volume) hb ho
    (Gram.realizes _ _ g) (corrected_weak _ ℓ J reciprocal_density g hc)

section Laws
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {σ : Ω → Q} {E : Wave →ₗ[ℂ] ℂ}

theorem no_smooth_law (k : Forced.Law (domain G) E μ σ)
    (hw : FiniteCost (inverse_observed hG) (E.comp (domain G).subtype) 1) : False := by
  have ho : OrderPositive (E.comp (domain G).subtype) :=
    fun p hp => k.ordered p.property hp
  have he := inverse_zero _ hG ho hw
  have hs := k.strict_pos (atom_mem (hG InverseNull.inverse_low)) Reciprocal.strict
  change E (atom metric.w) = 0 at he
  rw [he,Complex.zero_re] at hs
  exact lt_irrefl _ hs

include hG in
theorem no_smooth_correction (k : Forced.Law (domain G) E μ σ)
    (g : Gram (E.comp (domain G).subtype) J) (hc : Corrected J) : False :=
  no_smooth_law hG k (finite_cost _ _ J (Gram.realizes _ _ g)
    (corrected_weak _ _ J reciprocal_density g hc))

end Laws
#print axioms weak_iff
#print axioms corrected_ideal
#print axioms no_pair
#print axioms full_volume
#print axioms half_geometry
#print axioms no_smooth_law
#print axioms no_smooth_correction
end ADM.Quantum.ShiftBound
