import Formal.ClockWallCycle

/-!
Pay separately for the writes in each fixed coloring, the slides on
blank words and the excess mass off the single-wall space. Additional
motion on incorrect words can only raise the cost.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} [Fintype B] (f : Policy (graph n) B)
variable (e : (n:ZMod q) ≠ 0) (u : Space n q B → ℂ)
def strip (c : ZMod q) (a : State (graph n) B) := u (put c a)
def seeds (r : Index n q) := u (origin r.1 r.2 B)
def writes := ∑ c : ZMod q, ∑ t : ZMod n, within f (strip u c) t
def block (r s : Index n q) :=
  ∑ x, ∑ y, Laplacian.edge (Bond f) u (atIndex r x) (atIndex s y)
include e

omit [NeZero q] in
theorem block_lower (r s : Index n q) :
    (if s = r then 2*within f (strip u r.2) r.1 else 0) +
      Laplacian.edge adjacent (seeds u) r s ≤ block f u r s := by
  by_cases k : s = r
  · subst s
    rw [if_pos rfl,Laplacian.edge,if_neg (no_loop r),add_zero,within,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    simp only [block,Laplacian.edge, coordinates e,no_loop,true_and, false_and, or_false]
    exact le_rfl
  rw [if_neg k,zero_add]
  have b : Laplacian.edge adjacent (seeds u) r s =
      Laplacian.edge (Bond f) u (atIndex r (blank _ _)) (atIndex s (blank _ _)) := by
    simp only [Laplacian.edge, coordinates e, Ne.symm k,false_and,false_or,blank,and_true]; rfl
  rw [b]
  refine le_trans ?_ (single_le_sum (f := fun x => ∑ y, Laplacian.edge (Bond f) u
    (atIndex r x) (atIndex s y)) (fun _ _ => sum_nonneg fun _ _ => Laplacian.edge_nn ..)
      (mem_univ (blank (graph n) B)))
  exact single_le_sum (f := fun y => Laplacian.edge (Bond f) u (atIndex r (blank _ _)) (atIndex s y))
    (fun _ _ => Laplacian.edge_nn ..) (mem_univ (blank (graph n) B))

theorem movement :
    writes f u + kinetic (seeds u) ≤ (∑ z, ∑ y, Laplacian.edge (Bond f) u z y)/2 := by
  have d := sum_le_sum (s:=univ) fun r _ => sum_le_sum (s:=univ) fun s _ =>
    block_lower f e u r s
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,← mul_sum] at d
  have a : (∑ r : Index n q, within f (strip u r.2) r.1) = writes f u := by
    rw [Fintype.sum_prod_type,sum_comm]; rfl
  rw [a] at d
  rw [← edge_motion]
  refine le_trans ?_ (div_le_div_of_nonneg_right (inside_le e (fun z =>
    ∑ y, Laplacian.edge (Bond f) u z y) (fun _ => sum_nonneg fun _ _ =>
      Laplacian.edge_nn ..)) (by norm_num))
  suffices k : (∑ r, ∑ s, block f u r s) ≤ ∑ r : Index n q, ∑ x, ∑ y,
      Laplacian.edge (Bond f) u (atIndex r x) y by linarith
  refine sum_le_sum fun r _ => ?_
  unfold block
  rw [sum_comm]
  exact sum_le_sum fun _ _ => inside_le e _ fun _ => Laplacian.edge_nn ..

def labor (v : State (graph n) B → ℂ) := errors f v + ∑ t, within f v t

omit e in
theorem sum_strips :
    weight (reduce u) = ∑ c, weight (strip u c) := by
  simp only [weight,reduced_sq]
  rw [sum_comm]; rfl

theorem single_lower :
    weight u - (∑ c, weight (strip u c)) + (∑ c, labor f (strip u c)) +
      kinetic (seeds u) ≤ energy f u := by
  have d := penalty_le f e u
  have z : (∑ a, penalty f a * Complex.normSq (reduce u a)) = ∑ c, errors f (strip u c) := by
    simp only [reduced_sq,mul_sum,errors]
    rw [sum_comm]; rfl
  rw [z,sum_strips] at d
  rw [energy,Laplacian.energy]
  simp only [labor, sum_add_distrib]
  have h := movement f e u
  unfold writes at h
  linarith

theorem mass_difference : 0 ≤ weight u - (∑ c, weight (strip u c)) := by
  rw [← sum_strips]
  exact sub_nonneg.mpr (reduced_le e _)

end ClockNetwork.Wall
