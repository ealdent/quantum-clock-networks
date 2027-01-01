import TorusMotionGauge

/-! # The variable metric trace corrector has no third-order divergence

The weighted symbol is antisymmetric under exchange of the divergence index
and the last Hessian index. This identity only needs symmetry of the inverse
metric. The weight and all entries of the metric may be spatially varying. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusStaticKin (lap hess correction)
open TorusLapse (Cap)
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z z' : Q} {J J' : Tensor R} {a a' b : R} {ε δ m : ℝ}

/-- Twice the weighted principal coefficient of the corrector. -/
def correctorSymbol (a : R) (J : Tensor R) (i j k l : I) : R :=
  a * (J i j * J k l - J i k * J j l)

theorem correctorSymbol_swap (h : Sym J) (a : R) (i j k l : I) :
    correctorSymbol a J l j k i = -correctorSymbol a J i j k l := by
  unfold correctorSymbol
  rw [h l j,h k i,h l k,h j i]
  ring

theorem correctorSymbol_apply (a : R) (J : Tensor R) (f : R) (i j : I) :
    (a • correction J f) i j =
      ∑ k, ∑ l, correctorSymbol a J i j k l * hess f k l := by
  simp only [correction,lap,pair,both,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    sum_mul,mul_sum,mul_sub,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  unfold correctorSymbol
  ring

/-- The third derivatives vanish before taking any averages. -/
theorem principal_cancel (h : Sym J) (a f : R) (j : I) :
    ∑ i, ∑ k, ∑ l, correctorSymbol a J i j k l * chart.d i (hess f k l) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  let F (i l : I) := correctorSymbol a J i j k l * chart.d i (hess f k l)
  have he : (∑ i, ∑ l, F i l) = -(∑ i, ∑ l, F i l) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [F,hess,jac,grad]
    rw [correctorSymbol_swap h a i j k l,chart.commute i k,chart.commute i l,chart.commute k l]
    ring
  apply eval_ext
  intro x
  have hx := congrArg (eval x) he
  rw [map_neg] at hx
  change eval x (∑ i, ∑ l, F i l) = _
  rw [map_zero]
  linarith

/-- A coefficient applied to the Hessian, normalized as for gaugePart.
The second index is the free vector index. -/
def hitHess (C : I → I → I → I → R) (f : R) : Vec R :=
  (1/2:ℝ) • fun j => ∑ i, ∑ k, ∑ l, C i j k l * hess f k l

theorem div_weight_D_eq (z : Q) (a f : R) :
    divT chart (a • gaugePart z f) =
      hitHess (fun i j k l => chart.d i (correctorSymbol a (g z).b i j k l)) f := by
  have e : a • gaugePart z f = (1/2:ℝ) • (a • correction (g z).b f) := by
    funext i j
    simp only [gaugePart,Pi.smul_apply,smul_eq_mul,mul_smul_comm]
  rw [e,LatticeLift.div_scale,hitHess]
  congr 1
  funext j
  simp only [divT,correctorSymbol_apply,map_sum,Derivation.leibniz,smul_eq_mul,
    sum_add_distrib,principal_cancel (g z).sb,zero_add]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  exact mul_comm _ _


/-- The connection contribution is another Hessian coefficient. -/
theorem top_weight_D_eq (z : Q) (Γ : Connection R) (a f : R) :
    a • top Γ (gaugePart z f) =
      hitHess (fun i j k l => ∑ r, Γ j i r * correctorSymbol a (g z).b i r k l) f := by
  have e : a • gaugePart z f = (1/2:ℝ) • (a • correction (g z).b f) := by
    funext i j
    simp only [gaugePart,Pi.smul_apply,smul_eq_mul,mul_smul_comm]
  rw [← top_scale,e]
  funext j
  simp only [top,hitHess,LatticeLift.rate_pair,Pi.smul_apply]
  congr 1
  simp only [pair,correctorSymbol_apply,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by ring

#print axioms top_weight_D_eq
#print axioms principal_cancel
#print axioms div_weight_D_eq

end ADM.Quantum.Motion.Moving
