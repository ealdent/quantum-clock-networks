import GravFiniteLimit
import GravJointRate

/-! # Neither the variance reading nor the corrected dilation is in the weak closure of descended words -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
open HalfFock.Dilation (corrected corrected_apply euler_apply)
open ProfileScale (coefficient)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable {u : Interaction} {r : Critical u} {ι : Type*} {l : Filter ι} [l.NeBot]
  {A : ι → Operator u} {V : Bivariate → Space}

theorem Limit.polynomial (h : Limit u r l A V) (p : ℂ[X]) (e : V 1 = J (C p)) :
    p.eval 1 = p.eval 0 := by
  obtain ⟨_,h1,_⟩ := h.approx 1
  obtain ⟨g,hg⟩ := independent_closed h1
  rw [e] at hg
  have q : ∀ᵐ t : ℝ ∂μ, (p.eval (t:ℂ)) • WJ 1 = g := by
    have y : J (C p) = tensor (WJ p) (WJ 1) := by
      simpa only [Polynomial.map_one,mul_one] using J_product p 1
    rw [y] at hg
    filter_upwards [hg,tensor_ae (WJ p) (WJ 1),WJ_ae p] with t a b c
    rwa [b,c] at a
  obtain ⟨s,hs⟩ := q.exists
  have y : WJ (1:ℂ[X]) ≠ 0 := by
    rw [ne_eq,← map_zero WJ,WJ_inj.eq_iff]
    exact one_ne_zero
  have d : p = C (p.eval (s:ℂ)) := by
    apply WJ_inj
    apply Lp.ext
    filter_upwards [q,WJ_ae p,WJ_ae (C (p.eval (s:ℂ)))] with t a b c
    rw [b,c,eval_C]
    exact smul_left_injective ℂ y (a.trans hs.symm)
  rw [d,eval_C,eval_C]

theorem no_detector :
    ¬ Limit u r l A (fun p => packet u r (detector u r (canonical u p))) := by
  intro h
  have e := h.polynomial X (by rw [packet_apply,detector_at,universal_canonical,mul_one])
  rw [eval_X,eval_X] at e
  exact one_ne_zero e

theorem no_conjugate :
    ¬ Limit u r l A (fun p => packet u r (conjugate u r (canonical u p))) := by
  intro h
  have e := h.polynomial (coefficient • corrected 1) (by
    rw [packet_apply]
    apply congrArg J
    apply real_ext
    intro w
    rw [universal_eval,conjugate_at,physical_canonical,eval_one,eval_C])
  simp only [corrected_apply,euler_apply,derivative_one,mul_zero,zero_add,mul_one,
    eval_smul,eval_sub,eval_one,eval_X,smul_eq_mul,sub_self,sub_zero] at e
  norm_num [coefficient] at e

theorem Limit.variance (h : Limit u r l A V) (p : Bivariate) :
    Rate.varianceGraph (V p) (V (C X * p)) := by
  obtain ⟨g,hg⟩ := h.multiplier
  filter_upwards [hg p,hg (C X * p)] with t a b
  apply Lp.ext
  filter_upwards [a,b,Lp.coeFn_smul (t:ℂ) (V p t)] with w c d z
  rw [z,Pi.smul_apply,c,d,eval_mul,eval_C,eval_mul,eval_X,smul_eq_mul,mul_left_comm]

theorem no_dilation {s : ℝ} (hs : s ≠ 0) :
    ¬ Limit u r l A (fun p => Rate.evolve s (J p)) := by
  intro h
  have q := h.variance 1
  rw [mul_one] at q
  have k : Rate.varianceGraph (J 1) (J (C X)) := by
    have t := Rate.varianceGraph_packet u r (canonical u 1)
    rw [packet_canonical,packet_apply,detector_at,universal_canonical,mul_one] at t
    exact t
  have m := (Rate.varianceGraph_evolve s _ _).mpr k
  have f : (Real.exp (-((3/2)*s)):ℂ) • Rate.evolve s (J (C X)) = Rate.evolve s (J (C X)) := by
    apply Lp.ext
    filter_upwards [m,q] with t a b
    exact a.trans b.symm
  have n : Rate.evolve s (J (C X)) ≠ 0 := by
    rw [ne_eq,← map_zero (Rate.evolve s),(Rate.evolve s).injective.eq_iff,
      ← map_zero J,J_inj.eq_iff]
    exact C_ne_zero.mpr X_ne_zero
  have j := smul_left_injective ℂ n (f.trans (one_smul ℂ _).symm)
  rw [Complex.ofReal_eq_one,Real.exp_eq_one_iff,neg_eq_zero,mul_eq_zero] at j
  exact j.elim (by norm_num) hs

#print axioms Limit.polynomial
#print axioms no_detector
#print axioms no_conjugate
#print axioms Limit.variance
#print axioms no_dilation
end ADM.Quantum.GravJoint.Local
