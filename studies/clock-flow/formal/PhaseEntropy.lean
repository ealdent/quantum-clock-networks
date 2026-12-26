import ClockFlow.PhaseCover
import ClockFlow.PhaseBudget

/-! Lower bound for the cardinality of an approximate list, under a
finite group of changes of coordinates fixing a stationary pair. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open scoped ComplexConjugate
open Finset Cube Static
variable {I S : Type*} [DecidableEq I]

def piece (P Q : Panel I) (u v : Cell I) (x : Signs I) :=
  (P u v * conj (Q u v) * factor x u v).re

omit [DecidableEq I] in
theorem piece_bound (P Q : Panel I) (u v : Cell I) (x : Signs I) :
    |piece P Q u v x| ≤ (‖P u v‖^2+‖Q u v‖^2)/2 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,unit, RCLike.norm_conj,mul_one]
  linarith only [sq_nonneg (‖P u v‖-‖Q u v‖)]

theorem one_mean (P Q : Panel I) (u v : Cell I) (l : List (I × Bool))
    (all : ∀ j, j ∈ l) (x : Signs I) :
    smooth l (piece P Q u v) x ≤ (saved P u v+saved Q u v)/2 := by
  by_cases eq : Aligned u.1 u.2 v.1 v.2
  · have e : piece P Q u v = fun _ => piece P Q u v x := by
      funext y
      simp only [piece,retained _ _ _ eq]
    rw [e,smooth_const]
    unfold Aligned at eq
    rw [saved,saved,if_pos eq,if_pos eq]
    exact (le_abs_self _).trans (piece_bound P Q u v x)
  obtain ⟨j,h⟩ := changed u.1 u.2 v.1 v.2 eq
  have odd (y : Signs I) : piece P Q u v (Cube.flip j y) = - piece P Q u v y := by
    specialize h y
    change factor (Cube.flip j y) u v = -factor y u v at h
    simp only [piece,h,mul_neg,Complex.neg_re]
  unfold Aligned at eq
  rw [kill l (all j) _ odd]
  simp only [saved,if_neg eq,add_zero,zero_div,le_refl]

theorem one_bit (P Q : Panel I) (i : I) (t : Bool) (u v : Cell I) (x : Signs I) :
    |piece P Q u v x - piece P Q u v (Cube.flip (i,t) x)| ≤
    incident P i u v + incident Q i u v := by
  unfold incident
  rw [← mul_add]
  by_cases w : i ≠ u.1 ∧ i ≠ u.2 ∧ i ≠ v.1 ∧ i ≠ v.2
  · obtain ⟨a,b,c,d⟩ := w
    rw [piece,piece,undisturbed i t u v x a b c d,sub_self,abs_zero]
    exact mul_nonneg (tag_pos _ _ _) (by positivity)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (tag_cover i u v w))
  apply (abs_sub _ _).trans
  exact (add_le_add (piece_bound _ _ _ _ _) (piece_bound _ _ _ _ _)).trans_eq (add_halves _)

variable [Fintype I] {P Q : Panel I}

def score (P Q : Panel I) (x : Signs I) := ∑ u, ∑ v, piece P Q u v x

theorem mean (hp : Spread P) (hq : Spread Q)
    (l : List (I × Bool)) (all : ∀ j, j ∈ l) (x : Signs I) :
    smooth l (score P Q) x ≤ 3/4 := by
  have e : smooth l (score P Q) x = ∑ u, ∑ v, smooth l (piece P Q u v) x := by
    rw [show score P Q = fun y => ∑ u, ∑ v, piece P Q u v y from rfl,
      smooth_sum univ (fun u y => ∑ v, piece P Q u v y)]
    exact sum_congr rfl fun u _ => smooth_sum univ (piece P Q u) l x
  rw [e]
  apply (sum_le_sum fun u _ => sum_le_sum fun v _ => one_mean P Q u v l all x).trans
  simp only [← sum_div,sum_add_distrib]
  linarith only [fixed_mass hp,fixed_mass hq]

theorem small (hp : Spread P) (hq : Spread Q) :
    Small (score P Q) (8/Fintype.card I) := by
  rintro ⟨i,t⟩ x
  simp only [score,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply (sum_le_sum fun u _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun v _ => one_bit P Q i t u v x)).trans
  simp only [sum_add_distrib]
  exact (add_le_add (site_mass hp i) (site_mass hq i)).trans_eq (by rw [← add_div]; norm_num)

theorem exponential [Fintype S] [Nonempty I] {R : S → Panel I} {e : ℝ}
    (hp : Spread P) (hr : ∀ s, Spread (R s)) (tight : e ≤ 1/4)
    (cover : ∀ x, ∃ s, 1-e ≤ score P (R s) x) :
    Real.exp (Fintype.card I*(1/4-e)^2/64) ≤ Fintype.card S := by
  apply factor_cover (fun s => score P (R s)) (univ : Finset (I × Bool)).toList
    (by exact_mod_cast Fintype.card_pos) _ tight (fun s => small hp (hr s)) _ cover
  · simp [Fintype.card_prod,mul_comm]
  · exact fun s => mean hp (hr s) _ (by simp)

end ClockFlow.PhaseOrbit
