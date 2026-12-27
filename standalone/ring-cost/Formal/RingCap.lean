import Formal.RingInstruments

/-!
A per-edge budget on a compressed word-space effect. It adds through
local splits and bounds every complete receiver. A rank-one outcome
spends its entire budget exactly when the edge errors vanish.
-/
noncomputable section
namespace RingCap
open RingObservation RingAffine RingGram RingForest RingFourier RingScore
open RingCosine RingHaar RingProduct RingRun RingBorn RingInstruments Matrix
open scoped ComplexOrder MatrixOrder

variable {I E J K : Type} [Fintype I] [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype J] [DecidableEq J] [Nonempty J] {e : Basis E J K}
    {R : RingHaar.Ring E} {M : States E K} {N : I → States E K} {a : E}

def budget (A : Mat (Finset E)) (i : E) : ℝ :=
  (∑ s ∈ targets i, rate i s * ((sectorWeight A s + sectorWeight A (s.erase i))/2)) /
    (2 : ℝ)^Fintype.card E

def cap (e : Basis E J K) (M : States E K) := budget (reduce e M)

def Aligned (b : Finset E → ℂ) (U : Report E) :=
  ∀ i s, i ∈ s → response b s = U.value i * response b (s.erase i)

omit [Nonempty E] in
theorem weight_sum (A : I → Mat (Finset E)) (s : Finset E) :
    ∑ j, sectorWeight (A j) s = sectorWeight (∑ j, A j) s := by
  unfold sectorWeight
  split <;> simp only [Matrix.sum_apply,Complex.re_sum,Finset.sum_add_distrib,← Finset.sum_div]

omit [Nonempty E] in
theorem budget_sum (A : I → Mat (Finset E)) :
    ∑ j, budget (A j) = budget (∑ j, A j) := by
  funext i
  simp only [Finset.sum_apply,budget,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,weight_sum]

omit [DecidableEq J] [Nonempty J] [Nonempty E] in
theorem cap_sum (e : Basis E J K) (same : ∀ i, Change a M (N i)) (sum : ∑ i, N i a = M a) :
    ∑ i, cap e (N i) = cap e M := by
  rw [show (∑ i, cap e (N i)) = _ from budget_sum (fun i => reduce e (N i)),reduced_sum e same sum]
  rfl

theorem root (many : 2 ≤ Fintype.card E) :
    budget (1 : Mat (Finset E)) = fun _ => optimum (Fintype.card E) := by
  funext i
  have d (s : Finset E) : sectorWeight (1 : Mat (Finset E)) s = 1 := by
    simpa only [one_smul] using (sectorWeight_ref (1:ℝ) s)
  have half : ((1:ℝ) + 1) / 2 = 1 := by norm_num
  simp only [budget,d,half,mul_one,RingScore.weight_sum many]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem initial [DecidableEq K] (e : Basis E J K) (many : 2 ≤ Fintype.card E) :
    cap e (identity E K) = fun _ => optimum (Fintype.card E) := by
  have d : reduce e (identity E K) = 1 := by
    simpa only [one_smul,one_pow,identity] using reduce_mixed e (1:ℝ)
  rw [cap,d,root many]

theorem bound (R : RingHaar.Ring E) (b : Finset E → ℂ) (U : Report E) (i : E) :
    contribution R b U i ≤ budget (pureBlock b) i := by
  rw [contribution,edge_integral,budget]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro s _
  rw [sectorWeight_pure,sectorWeight_pure]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (rate_le _ _))
  linarith only [square b U i s,sq_nonneg (error b U i s)]

theorem tight (R : RingHaar.Ring E) {b : Finset E → ℂ} {U : Report E} (ok : Aligned b U) :
    contribution R b U = budget (pureBlock b) := by
  funext i
  rw [contribution,edge_integral,budget]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have z : error b U i s = 0 := by rw [error,ok i s ((target_mem _ _).mp hs),sub_self,norm_zero]
  rw [sectorWeight_pure,sectorWeight_pure]
  congr 1
  have eq := square b U i s
  rw [z] at eq
  linarith

/-- Even a joint rank-one receiver on all words has this upper bound.
    The rows include every refinement, with arbitrary unit reports. -/
theorem joint_bound (R : RingHaar.Ring E) (many : 2 ≤ Fintype.card E)
    (b : I → Finset E → ℂ) (U : I → Report E)
    (ok : ∑ j, pureBlock (b j) = 1) (i : E) :
    (∑ j, contribution R (b j) (U j) i) ≤ optimum (Fintype.card E) := by
  have d := congrFun (budget_sum (fun j => pureBlock (b j))) i
  rw [ok,root many,Finset.sum_apply] at d
  exact (Finset.sum_le_sum (fun j _ => bound R (b j) (U j) i)).trans_eq d

variable [Fintype K]

omit [DecidableEq J] [Nonempty J] in
theorem run_bound {x : E → ℝ} (h : Run e R M x) (i : E) : x i ≤ cap e M i := by
  induction h with
  | row v U =>
    unfold cap RingObservation.rank
    rw [reduce_pure]
    exact bound R _ U i
  | split ok same sum _ ih =>
    rw [← cap_sum e same sum,Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_le_sum fun j _ => ih j

/-- Equality is built with actual instruments throughout. -/
def Perfect (e : Basis E J K) (R : RingHaar.Ring E) (M : States E K) :=
  Procedure e R M (cap e M)

omit [DecidableEq J] [Nonempty J] in
theorem finish (v : Rows E K) (U : Report E) (ok : Aligned (signal e v) U) :
    Perfect e R (RingObservation.rank v) := by
  have h := Procedure.stop (e := e) (R := R) _ (RingTrace.pure_pos v) U
  rw [row_pay,tight R ok] at h
  unfold Perfect cap RingObservation.rank
  rw [reduce_pure]
  exact h

end RingCap
