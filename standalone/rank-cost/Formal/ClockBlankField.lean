import Formal.ClockProductGap
import Formal.ClockEnergySplit

/-!
Program energy at the all-blank words controls deviations of the
particle-position amplitudes perpendicular to the initial settings.
The remaining component is a single scalar wave on the physical graph.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Program
open Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

open Readout

variable [Fintype V] [Fintype B] (h : Field V) (u : Wave G B)

def column (t : V) (p : V → Bool) := top (u p) t

def component (t : V) := dot (init h) (column u t)

theorem blank_cost :
    ∑ t, field h (column u t) ≤ fieldCost h u := by
  unfold fieldCost field
  have q (a : V → ℝ) : (∑ i, a i / 2) = (∑ i, a i) / 2 := by
    simp only [div_eq_mul_inv,← sum_mul]
  rw [q]
  conv_rhs => lhs; rw [sum_comm]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun t _ => ?_
  have z := single_le_sum (s := univ)
    (f := fun x => Complex.normSq (mismatch h u p i b (t,x)))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ (blank G B))
  dsimp only at z
  rw [mismatch,if_pos (show (blank G B) i = none from rfl)] at z
  exact z

omit [Fintype B] in
theorem contraction (i j : V) :
    Complex.normSq (component h u i - component h u j) ≤
      ∑ p, Complex.normSq (top (u p) i - top (u p) j) := by
  have e := cauchy (init h) (fun p => top (u p) i - top (u p) j)
  rw [init_unit,one_mul] at e
  simpa only [component,column,dot,mul_sub,sum_sub_distrib,weight] using e

theorem compare (c : ℂ) :
    (∑ p, weight (fun i => top (u p) i - c * init h p)) ≤
      fieldCost h u + weight (fun i => component h u i - c) := by
  have e := sum_le_sum (s := univ) (fun i _ => projected_cost h (column u i) c)
  rw [sum_add_distrib] at e
  unfold weight
  rw [sum_comm]
  exact e.trans (add_le_add_right (blank_cost h u) _)

variable (F : Board G B)

def norm (u : Wave G B) := ∑ p, weight (u p)

def orthogonal := ∀ c : ℂ, norm u ≤ norm (fun p a => u p a - family F h c p a)

theorem pythagoras (c : ℂ) :
    norm (fun p a => u p a - family F h c p a) =
      norm u + norm (family F h c) - 2 * (∑ p, dot (family F h c p) (u p)).re := by
  have e (p) : weight (fun a => u p a - family F h c p a) =
      weight (u p) + weight (family F h c p) - 2 * (dot (family F h c p) (u p)).re := by
    simpa using difference (u p) (family F h c p) 1
  simp only [norm,e,sum_sub_distrib,sum_add_distrib,Complex.re_sum,mul_sum]

def orth := ∀ c, ∑ p, dot (family F h c p) (u p) = 0

theorem nearest (e : orth h u F) : orthogonal h u F := by
  intro c
  rw [pythagoras,e c,Complex.zero_re,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _)

end ClockNetwork.Program
