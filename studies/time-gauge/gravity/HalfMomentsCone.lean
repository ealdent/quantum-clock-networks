import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring

/-!
# Nonnegative polynomials on the positive half-line

Subtract the global minimum. An interior minimum supplies a double
factor, and a minimum at zero supplies a single factor of X.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open Polynomial Filter Topology
set_option maxHeartbeats 800000

def OnRay (p : ℝ[X]) := ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t

private theorem minimum {p : ℝ[X]} (h : OnRay p) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 ≤ t → p.eval a ≤ p.eval t := by
  obtain ⟨x,hx⟩ := (p.comp (X^2)).exists_forall_norm_le
  refine ⟨x^2,sq_nonneg x,fun t ht => ?_⟩
  have e := hx (Real.sqrt t)
  simp only [eval_comp,eval_pow,eval_X,Real.sq_sqrt ht,Real.norm_eq_abs,
    abs_of_nonneg (h _ ht),abs_of_nonneg (h _ (sq_nonneg x))] at e
  exact e

private theorem extend_nonneg {a : ℝ} (ha : 0 ≤ a) {q : ℝ[X]}
    (h : ∀ t : ℝ, 0 ≤ t → t ≠ a → 0 ≤ q.eval t) : OnRay q := by
  intro t ht
  by_cases e : t = a
  · subst t
    apply ge_of_tendsto (q.continuous.continuousWithinAt (s := Set.Ioi a) (x := a))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact h u (ha.trans (le_of_lt hu)) (ne_of_gt hu)
  exact h t ht e

private theorem degree_drop {p r : ℝ[X]} {a m : ℝ} (hp : 0 < p.natDegree)
    (e : p - C m = (X - C a) * r) : r.natDegree < p.natDegree := by
  by_cases hr : r = 0
  · simpa [hr] using hp
  have h := natDegree_sub_le p (C m)
  rw [e,natDegree_mul (X_sub_C_ne_zero a) hr,natDegree_X_sub_C,natDegree_C] at h
  omega

theorem OnRay.decompose {p : ℝ[X]} (h : OnRay p) (hp : 0 < p.natDegree) :
    ∃ m : ℝ, 0 ≤ m ∧ ∃ q : ℝ[X], q.natDegree < p.natDegree ∧ OnRay q ∧
      (p = C m + X*q ∨ ∃ a : ℝ, p = C m + (X-C a)^2*q) := by
  obtain ⟨a,ha,hmin⟩ := minimum h
  have hd : (X-C a) ∣ (p-C (p.eval a)) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨r,e⟩ := hd
  have hr := degree_drop hp e
  refine ⟨p.eval a,h a ha,?_⟩
  rcases ha.eq_or_lt with h0 | ha'
  · subst a
    simp only [map_zero,sub_zero] at e
    refine ⟨r,hr,extend_nonneg (le_rfl : (0:ℝ) ≤ 0) ?_,.inl ?_⟩
    · intro t ht ht0
      have hu := congrArg (eval t) e
      simp only [eval_sub,eval_C,eval_mul,eval_X] at hu
      exact nonneg_of_mul_nonneg_right (hu ▸ sub_nonneg.mpr (hmin t ht))
        (lt_of_le_of_ne ht (Ne.symm ht0))
    · rw [← e]; ring
  have hm : IsLocalMin (fun t => (p-C (p.eval a)).eval t) a := by
    filter_upwards [lt_mem_nhds ha'] with t ht
    simp only [eval_sub,eval_C]
    exact sub_le_sub (hmin _ (le_of_lt ht)) le_rfl
  have hdr : HasDerivAt (fun t => (p-C (p.eval a)).eval t) (r.eval a) a := by
    rw [e]
    simpa using (((hasDerivAt_id' a).sub_const a).mul (r.hasDerivAt a))
  have hdiv : X-C a ∣ r := dvd_iff_isRoot.mpr (hm.hasDerivAt_eq_zero hdr)
  obtain ⟨q,eq⟩ := hdiv
  have hq : q.natDegree < p.natDegree := by
    by_cases hq : q = 0
    · simpa [hq] using hp
    rw [eq,natDegree_mul (X_sub_C_ne_zero a) hq,natDegree_X_sub_C] at hr
    omega
  rw [eq,← mul_assoc,← sq] at e
  refine ⟨q,hq,extend_nonneg ha ?_,.inr ⟨a,?_⟩⟩
  · intro t ht hta
    have hu := congrArg (eval t) e
    simp only [eval_sub,eval_C,eval_mul,eval_X,eval_pow] at hu
    exact nonneg_of_mul_nonneg_right (hu ▸ sub_nonneg.mpr (hmin t ht))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hta))
  · rw [← e]; ring

#print axioms OnRay.decompose
end ADM.Quantum.HalfFock.Moments
