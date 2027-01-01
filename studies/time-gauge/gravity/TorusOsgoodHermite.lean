import TorusOsgoodAdj

/-! # Correctly normalized finite Gaussian Landau levels -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]


def step (i : κ) (μ : Multiset κ) : ℝ := Real.sqrt ((μ.count i:ℝ)+1)

omit [Fintype κ] in
theorem step_pos (i : κ) (μ : Multiset κ) : 0 < step i μ := by
  unfold step
  positivity

omit [Fintype κ] in
theorem step_sq (i : κ) (μ : Multiset κ) : (step i μ:ℂ)^2 = (μ.count i:ℂ)+1 := by
  unfold step
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem finite_factorials (μ : Multiset κ) : factorials μ = ∏ i, ((μ.count i).factorial:ℝ) := by
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro i _ hi
  simp only [Multiset.mem_toFinset] at hi
  simp [Multiset.count_eq_zero_of_notMem hi]

theorem factorial_step (i : κ) (μ : Multiset κ) :
    Real.sqrt (factorials (i ::ₘ μ)) = step i μ * Real.sqrt (factorials μ) := by
  have eq : factorials (i ::ₘ μ) = ((μ.count i:ℝ)+1) * factorials μ := by
    rw [finite_factorials,finite_factorials]
    have h : (μ.count i:ℝ)+1 =
        ∏ j : κ, (if i = j then (μ.count j:ℝ)+1 else 1) := by
      rw [Finset.prod_ite_eq,if_pos (Finset.mem_univ i)]
    rw [h,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j; simp [Nat.factorial_succ]
    · simp [Multiset.count_cons_of_ne (Ne.symm h),h]
  rw [eq,Real.sqrt_mul (by positivity),step]

def normFactor (μ ν : Multiset κ) : ℂ :=
  ↑(Real.sqrt (factorials μ)) * ↑(Real.sqrt (factorials ν))

omit [Fintype κ] in
theorem normFactor_ne (μ ν : Multiset κ) : normFactor μ ν ≠ 0 := by
  have hm := fact_positive μ
  have hn := fact_positive ν
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm).ne')
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne')

def hermite (μ ν : Multiset κ) : CF κ := fun z => (normFactor μ ν)⁻¹ * wick μ ν z

omit [Fintype κ] in
theorem hermite_pol (μ ν : Multiset κ) : WPoly (hermite μ ν) :=
  (WPoly.scalar _).mul (wick_pol μ ν)

omit [Fintype κ] in
theorem hermite_zero (ν : Multiset κ) : hermite 0 ν = fun z => conj (coeff ν z) := by
  have hz : factorials (0:Multiset κ) = 1 := by simp [factorials]
  funext z
  simp only [hermite,normFactor,hz,Real.sqrt_one,Complex.ofReal_one,one_mul,wick_zero,
    coeff,map_div₀,Complex.conj_ofReal]
  ring

theorem hermite_up (i : κ) (μ ν : Multiset κ) :
    create i (hermite μ ν) = fun z => (step i μ:ℂ) * hermite (i ::ₘ μ) ν z := by
  have hn : (step i μ : ℂ) ≠ 0 := by exact_mod_cast (step_pos i μ).ne'
  unfold hermite
  rw [create_times (wick_pol μ ν),wick_cons]
  funext z
  rw [normFactor,normFactor,factorial_step,Complex.ofReal_mul]
  field_simp

omit [Fintype κ] in
theorem ann_hermite (i : κ) (μ ν : Multiset κ) :
    annihilate i (hermite μ ν) = fun z =>
      (normFactor μ ν)⁻¹ * ((μ.count i:ℂ) * wick (μ.erase i) ν z) := by
  have e := ann_const i (normFactor μ ν)⁻¹
  have a := ann_wick i μ ν
  unfold annihilate at *
  unfold hermite
  rw [partialZ_mul (WPoly.scalar _).lines (wick_pol _ _).lines,e,a]
  simp

theorem hermite_down (i : κ) (μ ν : Multiset κ) :
    annihilate i (hermite (i ::ₘ μ) ν) = fun z => (step i μ:ℂ) * hermite μ ν z := by
  have hn : (step i μ : ℂ) ≠ 0 := by exact_mod_cast (step_pos i μ).ne'
  rw [ann_hermite,Multiset.count_cons_self,Multiset.erase_cons_head]
  funext z
  simp only [hermite,normFactor,factorial_step,Complex.ofReal_mul,Nat.cast_add,Nat.cast_one]
  rw [← step_sq i μ]
  field_simp

#print axioms hermite_up
#print axioms hermite_down
end ADM.Quantum.Osgood
