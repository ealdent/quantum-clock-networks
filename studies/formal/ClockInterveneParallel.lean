import Formal.ClockInterveneSimulate

/-! Parallel finite states and effects, with the product probability law derived from their Born weights. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable {I O : Type} [Fintype I]

def stack (f : I → Table A) : Table (I → A) := fun x y => ∏ i, f i (x i) (y i)
def series (I : Type) [Fintype I] (ρ : Table A) := stack (fun _ : I => ρ)
def energySum (I : Type) [Fintype I] (P : A → ℝ) (x : I → A) := ∑ i, P (x i)

theorem stacked {f : I → Table A} (h : ∀ i, Positive (f i)) : Positive (stack f) := by
  unfold Positive at h
  choose V k v g using h
  letI (i : I) : Fintype (V i) := k i
  refine ⟨(i : I) → V i,inferInstance,fun x p => ∏ i, v i (x i) (p i),?_⟩
  intro x y
  simp only [stack,g,map_prod,← prod_mul_distrib]
  exact Fintype.prod_sum (fun i a => v i (x i) a * conj (v i (y i) a))

variable [Fintype A] [DecidableEq I]
theorem series_state (I : Type) [Fintype I] [DecidableEq I] {ρ : Table A} (s : State ρ) :
    State (series I ρ) := by
  refine ⟨?_,stacked (fun _ => s.gram)⟩
  have h := s.one
  change ∑ x : I → A, ∏ i, ρ (x i) (x i) = 1
  rw [← Fintype.prod_sum (fun (_ : I) (a : A) => ρ a a)]
  simp [show ∑ a, ρ a a = 1 from h]

theorem distribution (f g : I → Table A) :
    weight (stack f) (stack g) = ∏ i, weight (f i) (g i) := by
  unfold weight
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]
  simp only [stack,prod_mul_distrib]

theorem real_weight {ρ F : Table A} (s : State ρ) (h : Positive F) :
    ((weight ρ F).re : ℂ) = weight ρ F := by
  apply conj_eq_iff_re.mp
  simp only [weight,map_sum,map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← entry_symm s.gram,← entry_symm h]

variable [Fintype O]

omit [Fintype A] in
theorem complete (T : Detector A O) (x y : A) :
    ∑ v, T.E v x y = diagOne x y := by
  have k := congrFun (congrFun T.full x) y
  simpa only [sum_apply] using k

omit [Fintype A] [DecidableEq I] in
theorem delta (x y : I → A) : (∏ i, diagOne (x i) (y i)) = diagOne x y := by
  by_cases z : x = y
  · simp [z,diagOne]
  obtain ⟨i,w⟩ := Function.ne_iff.mp z
  simp only [diagOne,if_neg z]
  exact prod_eq_zero (mem_univ i) (if_neg w)

def parallel (T : I → Detector A O) : Detector (I → A) (I → O) where
  E v := stack (fun i => (T i).E (v i))
  pos v := stacked fun i => (T i).pos _
  full := by
    funext x y
    simp only [sum_apply,stack]
    rw [← Fintype.prod_sum (fun i v => (T i).E v (x i) (y i))]
    simp only [complete,delta]

theorem independent (T : I → Detector A O) {ρ : I → Table A} (s : ∀ i, State (ρ i))
    (v : I → O) :
    (parallel T).output (stack ρ) v = ∏ i, (T i).output (ρ i) (v i) := by
  change (weight _ (stack _)).re = _
  rw [distribution]
  conv_rhs => rw [← Complex.ofReal_re (∏ i, _),Complex.ofReal_prod]
  exact congrArg Complex.re (prod_congr rfl fun i _ =>
    (real_weight (s i) ((T i).pos (v i))).symm)
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
