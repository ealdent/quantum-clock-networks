import GravInsertionReach

/-! # Rank-one variance actions with polynomial outputs in both variables -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

open HalfFock.Insertion (refining)
variable (u : Interaction) (r : Critical u)

theorem multiply_theta (b p : Test u) :
    multiply u (theta u b) p = multiply u b (theta u p) := by
  apply Weight.OrderTest.ext
  intro z
  change (theta u b).val.val z * p.val.val z = b.val.val z * (theta u p).val.val z
  rw [theta_val,theta_val]
  ring

theorem Realizable.shift {V : Bivariate → Space} (h : Realizable u r V) :
    Realizable u r (fun p => V (X*p)) := by
  obtain ⟨l,hl,hc⟩ := (strong_iff u r V).mp h
  apply Strong.realizable u r (l:=l) (c:=theta u)
  intro p
  simpa only [id_eq,universal_theta,← multiply_theta] using hc (theta u p)

/-- Extract the T^k coefficient while retaining all powers of θ. -/
def selectPower (k : ℕ) : Bivariate →ₗ[ℂ] Bivariate :=
  Polynomial.lsum fun n => (lcoeff ℂ k).smulRight (X^n : Bivariate)

theorem select_monomial (k n : ℕ) (q : ℂ[X]) :
    selectPower k (monomial n q) = q.coeff k • (X^n : Bivariate) := by
  rw [selectPower,Polynomial.lsum_apply,Polynomial.sum_monomial_index]
  · rfl
  exact map_zero _

theorem select_theta (k : ℕ) (p : Bivariate) :
    selectPower k (X*p) = X * selectPower k p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | monomial n q => rw [X_mul_monomial,select_monomial,select_monomial,pow_succ',mul_smul_comm]

def rank (k : ℕ) (q : Bivariate) : Bivariate →ₗ[ℂ] Space :=
  J.comp ((LinearMap.mulLeft ℂ q).comp (selectPower k))

theorem rank_apply (k : ℕ) (q p : Bivariate) : rank k q p = J (q * selectPower k p) := rfl

theorem rank_monomial (k n : ℕ) (q : Bivariate) (a : ℂ[X]) :
    rank k q (monomial n a) = a.coeff k • J (q * X^n) := by
  rw [rank_apply,select_monomial,mul_smul_comm,map_smul]

private theorem rank_scalar (k : ℕ) (a : ℂ[X]) :
    rank k (C a) = output ((lcoeff ℂ k).smulRight (WJ a)) := by
  apply LinearMap.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial j b =>
    rw [rank_monomial,output_monomial,C_mul_X_pow_eq_monomial,J_monomial]
    change b.coeff k • Rate.attach (WJ (X^j)) (WJ a) =
      Rate.attach (WJ (X^j)) (b.coeff k • WJ a)
    rw [map_smul]

theorem realize_rank (k : ℕ) (q : Bivariate) : Realizable u r (rank k q) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    have e : (fun p => rank k (a+b) (universal u r p)) =
        (fun p => rank k a (universal u r p)) + (fun p => rank k b (universal u r p)) := by
      funext p
      rw [Pi.add_apply,rank_apply,rank_apply,rank_apply,add_mul,map_add]
    rw [Realizable,e]
    exact (reachable u r).add_mem ha hb
  | monomial n q =>
    induction n with
    | zero =>
      rw [monomial_zero_left,rank_scalar]
      obtain ⟨c,hc⟩ := arbitrary u r ((lcoeff ℂ k).smulRight (WJ q))
      exact Strong.realizable u r (l:=refining) (c:=fun i => scalarSection u (c i)) hc
    | succ n ih =>
      have e : ⇑(rank k (monomial (n+1) q)) =
          (fun p => rank k (monomial n q) (X*p)) := by
        funext p
        rw [rank_apply,rank_apply,select_theta,← X_mul_monomial]
        apply congrArg J
        ring
      rw [e]
      exact ih.shift u r

#print axioms Realizable.shift
#print axioms select_theta
#print axioms rank_monomial
#print axioms realize_rank
end ADM.Quantum.GravJoint.Local
