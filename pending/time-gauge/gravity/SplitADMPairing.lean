import SplitADMRead
import SplitADMTracks
import SplitLimitTorus

/-! The nine canonical pairs implement the full symmetric-tensor
contraction. We first differentiate arbitrary leaves in all coordinates
simultaneously, before using properties particular to the ADM leaves. -/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Finset

def bundle (A B : Tensor R) : Data := fun u =>
  if u.2 then B u.1.1 u.1.2 else A u.1.1 u.1.2

def slope (e : E) (x : Data) (b : Bool) : Tensor R :=
  fun i j => val x (e.euler ((i,j),b))

def gen (e : E) (x : Data) : ℝ := avg (val x e)
def pb (a b : E) (x : Data) : ℝ := (Tree.fork (.leaf a) (.leaf b)).continuum x

theorem pb_eq (a b : E) (x : Data) : pb a b x =
    avg (pair (slope a x false) (slope b x true) - pair (slope a x true) (slope b x false)) := by
  rw [pb, Tree.continuum_expansion, Tree.expansion, Tree.expansion, Tree.expansion,
    Expr.functional, Expr.value_bracket, Fintype.sum_prod_type]
  simp only [sum_sub_distrib, pair]
  rfl

theorem pb_swap (a b : E) (x : Data) : pb a b x = -pb b a x := by
  rw [pb_eq, pb_eq, pair_comm (slope a x false), pair_comm (slope a x true),
    ← map_neg, neg_sub]

private theorem tracks_op {F : ℝ → R} {a b : R} (u : Tracks F (a,b)) (o : Op) :
    Tracks (fun t => torusModel.act o (F t)) (torusModel.act o a, torusModel.act o b) := by
  cases o with
  | move _ => exact u
  | diff i _ b | edge i _ b =>
    cases b
    · exact u.d i
    · exact ⟨congrArg _ u.start, (u.rate.d i).neg⟩

theorem total_track (e : E) (x v : Data) :
    Tracks (fun t : ℝ => val (x + t • v) e)
      (val x e, ∑ j, e.tangent torusModel x j (v j)) := by
  unfold val
  induction e with
  | coeff f =>
    simp only [Expr.value, Expr.tangent, sum_const_zero]
    exact Tracks.const _
  | field i =>
    simp only [Expr.value, Expr.tangent]
    rw [sum_ite_eq, if_pos (mem_univ _)]
    exact Tracks.line _ _
  | add _ _ h k =>
    simp only [Expr.value, Expr.tangent, sum_add_distrib]
    exact h.add k
  | sub _ _ h k =>
    simp only [Expr.value, Expr.tangent, sum_sub_distrib]
    exact h.sub k
  | mul _ _ h k =>
    simp only [Expr.value, Expr.tangent, sum_add_distrib, ← sum_mul, ← mul_sum]
    exact h.mul k
  | step o _ h =>
    simp only [Expr.value, Expr.tangent, ← map_sum]
    exact tracks_op h o

theorem gen_derivative (e : E) (x : Data) (H Y : Tensor R) :
    HasDerivAt (fun t : ℝ => gen e (x + t • bundle H Y))
      (avg (pair (slope e x false) H + pair (slope e x true) Y)) 0 := by
  have he : avg (∑ j, e.tangent torusModel x j (bundle H Y j)) =
      avg (∑ j, val x (e.euler j) * bundle H Y j) := by
    rw [map_sum, map_sum]
    exact sum_congr rfl fun j _ => e.euler_identity torusModel torus_parts x j _
  have ht := (total_track e x (bundle H Y)).average
  change HasDerivAt _ (avg (∑ j, e.tangent torusModel x j (bundle H Y j))) _ at ht
  rw [he, Fintype.sum_prod_type] at ht
  simp only [Fintype.sum_bool, sum_add_distrib, Fintype.sum_prod_type] at ht
  rw [add_comm]
  exact ht

theorem project_pair {B : Tensor R} (hb : Sym B) (A : Tensor R) :
    pair (project A) B = pair A B := by
  rw [project, pair_comm, pair_mul, pair_add, pair_transpose, sym_transpose hb,
    pair_comm B, ← two_mul, ← mul_assoc, mul_comm (half R), two_half, one_mul]

theorem metric_line (x : Data) (H Y : Tensor R) (t : ℝ) :
    metric (x + t • bundle H Y) = metric x + t • project H := by
  funext i j
  change half R * ((raw x false i j + t • H i j) + (raw x false j i + t • H j i)) =
    half R * (raw x false i j + raw x false j i) + t • (half R * (H i j + H j i))
  simp only [Algebra.smul_def]
  ring

theorem momentum_line (x : Data) (H Y : Tensor R) (t : ℝ) :
    momentum (x + t • bundle H Y) = momentum x + t • project Y := by
  funext i j
  change half R * ((raw x true i j + t • Y i j) + (raw x true j i + t • Y j i)) =
    half R * (raw x true i j + raw x true j i) + t • (half R * (Y i j + Y j i))
  simp only [Algebra.smul_def]
  ring

theorem project_zero : project 0 = 0 := project_eq fun _ _ => rfl

private theorem mean_separates {f g : R} (h : ∀ v, avg (f*v) = avg (g*v)) : f = g := by
  have hz : avg ((f-g)*(f-g)) = 0 := by
    rw [sub_mul, map_sub, h, sub_self]
  apply eval_ext
  intro y
  by_contra hne
  have hp := avg_pos_of_point ((f-g)*(f-g))
    (fun x => by rw [map_mul]; exact mul_self_nonneg _) y
    (by rw [map_mul, map_sub]; exact mul_self_pos.mpr (sub_ne_zero.mpr hne))
  exact hp.ne' hz

theorem tensor_separates {A B : Tensor R} (h : ∀ Y, avg (pair A Y) = avg (pair B Y)) : A = B := by
  funext i j
  apply mean_separates
  intro v
  let Y : Tensor R := fun a b => if a = i then if b = j then v else 0 else 0
  simpa [pair, Y] using h Y

#print axioms pb_eq
#print axioms pb_swap
#print axioms total_track
#print axioms gen_derivative
#print axioms project_pair
#print axioms metric_line
#print axioms momentum_line
#print axioms project_zero
#print axioms tensor_separates

end ADM.SplitADM
