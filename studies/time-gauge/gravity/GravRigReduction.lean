import GravRigConstraint

/-! # Algebraic elimination of every positive power of the variance -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rig
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae weight amp amp_pos law_integrable law_integral)
open Conditional
open Gowdy.History
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2360

open GravStationary (Test physical physical_canonical physical_theta canonical universal
  conjugate_at at_monomial)
open HalfFock.Dilation (corrected_apply euler_pow)
open ProfileScale (coefficient)
variable (u : Interaction) (r : Stationary.Critical u) (k : ℝ)

private def ReducedTo (F : ℝ → ℂ[X]) : Prop :=
  ∃ h : Test u, ∃ q : ℂ[X], ∀ z : ℝ,
    F z = physical u r z (constraint u r k h) + C (q.eval (z:ℂ))

variable {u r k} {F G : ℝ → ℂ[X]}

private theorem ReducedTo.add (h : ReducedTo u r k F) (g : ReducedTo u r k G) :
    ReducedTo u r k (F+G) := by
  obtain ⟨p,f,hf⟩ := h
  obtain ⟨q,g,hg⟩ := g
  refine ⟨p+q,f+g,fun z => ?_⟩
  rw [Pi.add_apply,hf,hg,map_add,map_add,eval_add,map_add]
  abel

private theorem ReducedTo.smul (h : ReducedTo u r k F) (a : ℂ) :
    ReducedTo u r k (a • F) := by
  obtain ⟨p,f,hf⟩ := h
  refine ⟨a • p,a • f,fun z => ?_⟩
  rw [Pi.smul_apply,hf,smul_add,map_smul,map_smul,eval_smul,smul_eq_mul,map_mul,C_mul']

variable (u r k)

private def vector (n m : ℕ) : ℝ → ℂ[X] := fun z => (z:ℂ)^n • (X^m : ℂ[X])

private def term (n m : ℕ) := canonical u (monomial n (X^m))

private theorem term_physical (n m : ℕ) (z : ℝ) :
    physical u r z (term u n m) = vector n m z := by
  rw [term,physical_canonical,at_monomial]
  rfl

private def leading : ℂ := -(coefficient*(1/2:ℂ))

private theorem leading_ne : leading ≠ 0 := by
  rw [leading,coefficient]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (by norm_num)) (neg_ne_zero.mpr Complex.I_ne_zero)) (by norm_num))

private def centre (m : ℕ) := coefficient*((m:ℂ)+1/2)

/-- The coefficient of the next power of T is a nonzero constant,
independent of m, n, θ and k. -/
private theorem recurrence (n m : ℕ) :
    (fun z => physical u r z (constraint u r k (term u n m))) =
      (leading • vector n (m+1) + centre m • vector n m) + (k:ℂ) • vector (n+1) m := by
  funext z
  simp only [constraint_apply,map_add,map_smul,conjugate_at,physical_theta,
    term_physical,Pi.add_apply,Pi.smul_apply,vector,map_smul,corrected_apply,euler_pow,
    sub_mul,one_mul,pow_succ' X m,pow_succ' (z:ℂ) n,leading,centre]
  module

private theorem vector_reduction (m n : ℕ) : ReducedTo u r k (vector n m) := by
  induction m generalizing n with
  | zero =>
    refine ⟨0,X^n,fun z => ?_⟩
    rw [map_zero,map_zero,zero_add,eval_pow,eval_X,vector,pow_zero,← C_mul',mul_one]
  | succ m ih =>
    have he : ReducedTo u r k (fun z => physical u r z (constraint u r k (term u n m))) := by
      exact ⟨term u n m,0,fun _ => by rw [eval_zero,map_zero,add_zero]⟩
    rw [recurrence] at he
    have h := (he.add ((ih (n+1)).smul (-(k:ℂ)))).add ((ih n).smul (-(centre m)))
    rw [neg_smul,neg_smul,add_neg_cancel_right,add_neg_cancel_right] at h
    simpa only [inv_smul_smul₀ leading_ne] using h.smul leading⁻¹

private theorem reduce_label (n : ℕ) (p : ℂ[X]) :
    ReducedTo u r k (fun z => (z:ℂ)^n • p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he := hp.add hq
    simpa only [Pi.add_def,smul_add] using he
  | monomial m c =>
    rw [← C_mul_X_pow_eq_monomial,C_mul']
    have e : (fun z : ℝ => (z:ℂ)^n • (c • (X^m : ℂ[X]))) = c • vector n m := by
      funext z
      exact smul_comm _ _ _
    rw [e]
    exact (vector_reduction u r k _ _).smul _

theorem eliminate (p : Test u) :
    ∃ h : Test u, ∃ q : ℂ[X], ∀ z : ℝ,
      physical u r z p = physical u r z (constraint u r k h) + C (q.eval (z:ℂ)) := by
  change ReducedTo u r k (fun z => physical u r z p)
  refine GravStationary.lift_induction u (fun v => ReducedTo u r k (fun z => physical u r z v))
    ?_ ?_ ?_ p
  · intro n v
    simp_rw [GravStationary.physical_lift]
    exact reduce_label _ _ _ _ _
  · intro a b ha hb
    simp_rw [map_add]
    exact ha.add hb
  · intro c a ha
    simp_rw [map_smul]
    exact ha.smul c

#print axioms eliminate
end ADM.Quantum.GravJoint.Rig
