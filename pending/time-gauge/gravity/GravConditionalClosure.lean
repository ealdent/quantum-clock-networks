import GravConditionalCurrent

/-! # The obstruction survives closure of the sum

A sequence can have strongly convergent total outputs even when its
individual metric and gravitational outputs diverge. Only the sum and
the input are required to converge here.
-/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open Rate (evolve tail logEvent)
variable {v w d : Space}

theorem FibreReal.sub_shift (h : FibreReal v w) (c : ℝ) : FibreReal v (w - (c:ℂ) • v) := by
  filter_upwards [h,Lp.coeFn_sub w ((c:ℂ) • v),Lp.coeFn_smul (c:ℂ) v] with t a b g
  rw [b,Pi.sub_apply,g,Pi.smul_apply,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,a]

theorem FibreReal.of_theta (h : Rate.thetaGraph v w) (k : ℝ) :
    FibreReal v ((k:ℂ) • w) := by
  filter_upwards [h,Lp.coeFn_smul (k:ℂ) w] with t ht e
  rw [e,Pi.smul_apply]
  have hE : Energy k (v t) ((k:ℂ) • w t) := by
    filter_upwards [ht,Lp.coeFn_smul (k:ℂ) (w t)] with z a b
    rw [b,Pi.smul_apply,smul_eq_mul,a,mul_assoc]
  exact hE.symmetric hE

variable (u : Interaction) (r : Stationary.Critical u)

/-- This is a superset of the graph of any one fixed common-domain sum.
The gravitational term can even vary from one approximant to the next. -/
def sums : Set (Space × Space) :=
  {p | ∃ y w, (p.1,y) ∈ Rate.graph u r ∧ FibreReal p.1 w ∧ p.2 = y+w}

/-- All clock tails in the natural time variable are Lipschitz with
constant at most the norm times the residual at any real energy. -/
theorem tail_bound (h : (v,d) ∈ closure (sums u r)) (s t c : ℝ) :
    |tail v ((3/2)*t) - tail v ((3/2)*s)| ≤
      ‖v‖ * ‖d - (c:ℂ) • v‖ * |t-s| := by
  have ht (a : ℝ) : Continuous (fun x : Space × Space => tail x.1 ((3/2)*a)) :=
    (((logEvent (measurableSet_Ioi (a:=(3/2)*a))).continuous.comp continuous_fst).norm.pow 2)
  have hb : Continuous (fun x : Space × Space => ‖x.1‖ * ‖x.2-(c:ℂ) • x.1‖ * |t-s|) :=
    (continuous_fst.norm.mul (continuous_snd.sub (continuous_fst.const_smul (c:ℂ))).norm).mul continuous_const
  let E : Set (Space × Space) := {x | |tail x.1 ((3/2)*t) - tail x.1 ((3/2)*s)| ≤
    ‖x.1‖ * ‖x.2-(c:ℂ) • x.1‖ * |t-s|}
  have hC : IsClosed E := isClosed_le ((ht t).sub (ht s)).abs hb
  have hsub : sums u r ⊆ E := by
    rintro ⟨a,b⟩ ⟨y,w,ha,hw,he⟩
    change (a,y) ∈ Rate.graph u r at ha
    change FibreReal a w at hw
    have e := current_estimate u r ha (hw.sub_shift c) (measurableSet_Ioi (a:=0)) s t
    change |tail (evolve t a) 0 - tail (evolve s a) 0| ≤ ‖a‖ * ‖y + (w - (c:ℂ) • a)‖ * |t-s| at e
    change b = y+w at he
    rw [Rate.tail_evolve,Rate.tail_evolve,zero_add,zero_add,← add_sub_assoc,← he] at e
    exact e
  have he : closure (sums u r) ⊆ E := closure_minimal hsub hC
  change (v,d) ∈ E
  exact he h


theorem no_normalizable_eigenvector (c : ℝ) (h : (v,(c:ℂ) • v) ∈ closure (sums u r)) :
    v = 0 := by
  apply Rate.equal_tails_zero v (s:=1) (t:=0) one_ne_zero
  funext b
  have e := tail_bound u r h (b/(3/2)) (1+b/(3/2)) c
  rw [sub_self,norm_zero,mul_zero,zero_mul,mul_add,mul_div_cancel₀ _ (by norm_num : (3/2:ℝ) ≠ 0),
    mul_one,add_comm] at e
  rw [Rate.tail_evolve,Rate.evolve_zero,mul_one]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp e)

theorem no_normalizable_sum (h : (v,(0:Space)) ∈ closure (sums u r)) : v = 0 := by
  apply no_normalizable_eigenvector u r 0
  simpa only [Complex.ofReal_zero,zero_smul] using h

theorem no_stationary_ray (k c : ℝ) {y : Space}
    (hv : (v,y) ∈ Rate.graph u r) (hw : Rate.thetaGraph v w)
    (he : y + (k:ℂ) • w = (c:ℂ) • v) : v = 0 := by
  apply no_normalizable_eigenvector u r c
  exact subset_closure ⟨y,(k:ℂ) • w,hv,FibreReal.of_theta hw k,he.symm⟩

#print axioms tail_bound
#print axioms no_normalizable_eigenvector
#print axioms no_normalizable_sum
#print axioms no_stationary_ray
end ADM.Quantum.GravJoint.Conditional
