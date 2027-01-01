import TorusAntiWickPhysical

/-! # Multiplying a Fock transform by one conjugate coordinate -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Occupation
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {κ : Type} [DecidableEq κ]

theorem factorials_cons (i : κ) (μ : Multiset κ) :
    factorials (i ::ₘ μ) = ((μ.count i : ℝ) + 1) * factorials μ := by
  let s := insert i μ.toFinset
  have hi : i ∈ s := Finset.mem_insert_self _ _
  have he : factorials μ = ∏ j ∈ s, ((μ.count j).factorial : ℝ) := by
    refine Finset.prod_subset (Finset.subset_insert _ _) fun j _ hj => ?_
    simp [Multiset.count_eq_zero_of_notMem (show j ∉ μ by simpa using hj)]
  rw [he,factorials,Multiset.toFinset_cons,
    ← Finset.mul_prod_erase _ _ hi,
    ← Finset.mul_prod_erase s (fun j => ((μ.count j).factorial : ℝ)) hi,
    Multiset.count_cons_self,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by
    rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hj).1]

theorem coeff_raise (i : κ) (μ : Multiset κ) (z : κ → ℂ) :
    (Real.sqrt ((μ.count i : ℝ) + 1) : ℂ) * coeff (i ::ₘ μ) z = z i * coeff μ z := by
  have hp : (Real.sqrt ((μ.count i : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [coeff,coeff,factorials_cons,Real.sqrt_mul (by positivity),Complex.ofReal_mul,
    Bargmann.mono_cons,← mul_div_assoc,← mul_div_assoc,mul_div_mul_left _ _ hp]

/-- Coefficients indexed by the *original* occupation. The corresponding
basis vector is indexed by the occupation with one extra particle at i. -/
def raised (i : κ) (x : Fock κ) (μ : Multiset κ) : ℂ :=
  (Real.sqrt ((μ.count i : ℝ) + 1) : ℂ) * x μ

theorem raised_sq (i : κ) (x : Fock κ) (μ : Multiset κ) :
    ‖raised i x μ‖^2 = ‖x μ‖^2 + (μ.count i : ℝ) * ‖x μ‖^2 := by
  rw [raised,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity),add_mul,one_mul,add_comm]

theorem raised_term_ae (i : κ) (x : Fock κ) (μ : Multiset κ) :
    ∀ᵐ z ∂law κ, (raised i x μ • mode (i ::ₘ μ) : Lp ℂ 2 (law κ)) z =
      conj (z i) * (x μ • mode μ : Lp ℂ 2 (law κ)) z := by
  filter_upwards [Lp.coeFn_smul (raised i x μ) (mode (i ::ₘ μ)),Lp.coeFn_smul (x μ) (mode μ),
    mode_ae (i ::ₘ μ),mode_ae μ] with z h h' e e'
  have he := congrArg (starRingEnd ℂ) (coeff_raise i μ z)
  rw [map_mul,Complex.conj_ofReal,map_mul] at he
  rw [h,h',Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,e,e',raised,
    mul_right_comm,he]
  ring

theorem raised_partial_ae (i : κ) (x : Fock κ) (s : Finset (Multiset κ)) :
    ∀ᵐ z ∂law κ, (∑ μ ∈ s, raised i x μ • mode (i ::ₘ μ) : Lp ℂ 2 (law κ)) z =
      conj (z i) * (∑ μ ∈ s, x μ • mode μ : Lp ℂ 2 (law κ)) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (law κ)] with z hz
    simp only [hz,Pi.zero_apply,mul_zero]
  | @insert μ s hμ ih =>
    simp only [Finset.sum_insert hμ]
    filter_upwards [ih,raised_term_ae i x μ,
      Lp.coeFn_add (raised i x μ • mode (i ::ₘ μ)) (∑ ν ∈ s, raised i x ν • mode (i ::ₘ ν)),
      Lp.coeFn_add (x μ • mode μ) (∑ ν ∈ s, x ν • mode ν)] with z h e a b
    simp only [a,b,Pi.add_apply,e,h,mul_add]

#print axioms coeff_raise
#print axioms raised_partial_ae

end ADM.Quantum.AntiWick.Infinite.Occupation
