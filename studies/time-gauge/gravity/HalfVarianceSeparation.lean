import HalfVariancePolynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Order.Interval.Set.Infinite

/-! # Finite tests cannot kill all multiples of a nonzero gradient -/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open TorusSpace Set
open scoped Polynomial
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 235000

private theorem multiplier {x : Point} :
    ∃ u : R, eval x u ≠ 0 ∧ ∃ y, eval y u = 0 := by
  by_cases h : eval x (sn 0) = 0
  · refine ⟨cs 0,?_,fun _ => Real.pi/2,Real.cos_pi_div_two⟩
    intro hc
    have e := congrArg (eval x) (circle 0)
    rw [map_add,map_pow,map_pow,h,hc,map_one] at e
    norm_num at e
  · exact ⟨sn 0,h,0,Real.sin_zero⟩

private def testMap (s : Finset R) (w : R) : ℝ[X] →ₗ[ℝ] (↥s → ℝ) where
  toFun q f := avg (f.val * Polynomial.aeval w q)
  map_add' p q := by
    funext f
    rw [map_add,mul_add,map_add]
    rfl
  map_smul' r p := by
    funext f
    rw [map_smul,mul_smul_comm,map_smul]
    rfl

private theorem kernel_witness (s : Finset R) (w : R) :
    ∃ q : ℝ[X], q ≠ 0 ∧ ∀ f ∈ s, B f (Polynomial.aeval w q) = 0 := by
  have hi : ¬Function.Injective (testMap s w) := fun h =>
    Polynomial.not_finite (R:=ℝ) (FiniteDimensional.of_injective _ h)
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨q,hq,h⟩ := hi
  refine ⟨q,h,fun f hf => ?_⟩
  have e : avg (f * Polynomial.aeval w q) = 0 := congrFun hq ⟨f,hf⟩
  rw [B,e,Complex.ofReal_zero]

theorem finite_tests_separate (s : Finset R) (F : R)
    (h : ∀ k, (∀ f ∈ s, B f k = 0) → ∀ g, avg (F*(k*g)) = 0) : F = 0 := by
  by_contra hF
  obtain ⟨x,hx⟩ : ∃ x, eval x F ≠ 0 := by
    by_contra! hz
    exact hF (eval_ext (fun x => (hz x).trans (map_zero (eval x)).symm))
  obtain ⟨u,hu,y,hy⟩ := multiplier (x:=x)
  let w := (u*F)^2
  have hw : 0 < eval x w := by
    unfold w
    rw [map_pow,map_mul]
    exact sq_pos_of_ne_zero (mul_ne_zero hu hx)
  have hw' : eval y w = 0 := by simp [w,hy]
  obtain ⟨q,hq,he⟩ := kernel_witness s w
  let k := Polynomial.aeval w q
  have hk : F*k = 0 := by
    by_contra hn
    have hp := variance_pos hn
    exact hp.ne' (by rw [variance,mul_assoc F k _]; exact h k he _)
  have hi := intermediate_value_univ y x (smooth w).continuous
  rw [hw'] at hi
  apply hq
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite hw).mono
  intro r hr
  obtain ⟨z,hz⟩ := hi ⟨hr.1.le,hr.2.le⟩
  change eval z w = r at hz
  have hf : eval z F ≠ 0 := by
    intro hf
    have e : eval z w = 0 := by simp [w,hf]
    exact hr.1.ne' (hz.symm.trans e)
  have hl := congrArg (eval z) hk
  rw [map_mul,map_zero] at hl
  have hqz : eval z (Polynomial.aeval w q) = 0 := (mul_eq_zero.mp hl).resolve_left hf
  change q.eval r = Polynomial.eval r (0:ℝ[X])
  rw [Polynomial.eval_zero,← hz,← Polynomial.coe_aeval_eq_eval,
    Polynomial.aeval_algHom_apply,hqz]

#print axioms finite_tests_separate
end ADM.Quantum.HalfFock.Variance
