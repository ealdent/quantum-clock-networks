import GravInsertionRigidity
import GravInsertionGraph
import GravInsertionJoint

/-! # The cost of every imitation of nonzero clock translation diverges -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
open Weight
open HalfFock (P)
open HalfFock.Variance (poly moment)
open HalfFock.Insertion (cost probeSum probeSum_poly diagonal diagonal_nonneg)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {u : Interaction} {r : Critical u} {c : ι → Test u} {V : Bivariate → Space}

theorem Incoming.diagonal (h : Incoming u r l c V) {B : ℝ}
    (hB : ∃ᶠ i in l, budget u r (c i) ≤ B) (p : Bivariate) :
    ∀ᵐ t : ℝ ∂μ, ∀ᵐ w : ℝ ∂μ,
      V p t w = V 1 t w * (p.eval (C (w:ℂ))).eval (t:ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [h.add]
    filter_upwards [hp,hq,Lp.coeFn_add (V p) (V q)] with t e f k
    rw [k,Pi.add_apply]
    filter_upwards [e,f,Lp.coeFn_add (V p t) (V q t)] with w a b d
    rw [d,Pi.add_apply,a,b,eval_add,eval_add,mul_add]
  | monomial n q =>
    induction n with
    | zero =>
      rw [monomial_zero_left]
      filter_upwards [h.scalar hB q] with t he
      rw [he]
      filter_upwards [Lp.coeFn_smul (q.eval (t:ℂ)) (V 1 t)] with w a
      rw [a,Pi.smul_apply,smul_eq_mul,eval_C,mul_comm]
    | succ n ih =>
      rw [← X_mul_monomial]
      filter_upwards [h.theta (monomial n q),ih] with t e f
      filter_upwards [e,f] with w a b
      rw [a,b,eval_mul,eval_X,eval_mul,eval_C]
      ring

theorem Incoming.diverges (h : Incoming u r l c V)
    (hn : ¬ ∀ q : ℂ[X], ∀ᵐ t : ℝ ∂μ, V (C q) t = q.eval (t:ℂ) • V 1 t) :
    Tendsto (fun i => budget u r (c i)) l atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  by_contra hk
  have hb : ∃ᶠ i in l, budget u r (c i) ≤ B :=
    (not_eventually.mp hk).mono fun i e => le_of_not_ge e
  exact hn (h.scalar hb)

theorem moved (s : ℝ) (hs : s ≠ 0) :
    ¬ Rate.varianceGraph (Rate.evolve s (J 1)) (Rate.evolve s (J (C X))) := by
  intro h
  have k : Rate.varianceGraph (J 1) (J (C X)) := by
    filter_upwards [J_eval 1,J_eval (C X)] with t e f
    apply Lp.ext
    filter_upwards [e,f,Lp.coeFn_smul (t:ℂ) (J 1 t)] with w a b d
    rw [d,Pi.smul_apply,b,a,eval_one,eval_one,eval_C,eval_X,smul_eq_mul,mul_one]
  have m := (Rate.varianceGraph_evolve s _ _).mpr k
  have f : (Real.exp (-((3/2)*s)):ℂ) • Rate.evolve s (J (C X)) = Rate.evolve s (J (C X)) := by
    apply Lp.ext
    filter_upwards [m,h] with t a b
    exact a.trans b.symm
  have n : Rate.evolve s (J (C X)) ≠ 0 := by
    rw [ne_eq,← map_zero (Rate.evolve s),(Rate.evolve s).injective.eq_iff,
      ← map_zero J,J_inj.eq_iff]
    exact C_ne_zero.mpr X_ne_zero
  have j := smul_left_injective ℂ n (f.trans (one_smul ℂ _).symm)
  rw [Complex.ofReal_eq_one,Real.exp_eq_one_iff,neg_eq_zero,mul_eq_zero] at j
  exact j.elim (by norm_num) hs

theorem dilation_cost {s : ℝ} (hs : s ≠ 0)
    (h : Incoming u r l c (fun p => Rate.evolve s (J p))) :
    Tendsto (fun i => budget u r (c i)) l atTop := by
  apply h.diverges
  intro hv
  exact moved s hs (by simpa only [eval_X,Rate.varianceGraph] using hv X)

open HalfFock.Insertion (Index refining)

theorem price (u : Interaction) (r : Critical u) {s : ℝ} (hs : s ≠ 0) :
    ∃ b : Index → P, (∀ p : Test u, Tendsto
        (fun i => packet u r (insertScalar u (b i) p)) refining
        (𝓝 (Rate.evolve s (packet u r p)))) ∧
      Tendsto (fun i => budget u r (scalarSection u (b i))) refining atTop := by
  obtain ⟨b,hb⟩ := imitate u r s
  exact ⟨b,hb,dilation_cost hs (fun p => Weak.strong (hb p))⟩
#print axioms Incoming.diagonal
#print axioms Incoming.diverges
#print axioms moved
#print axioms dilation_cost
#print axioms price
end ADM.Quantum.GravJoint.Local
