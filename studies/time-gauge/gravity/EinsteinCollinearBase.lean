import EinsteinVertex

/-! # Two plane-wave variations of the connection
Separate the trace term of the Einstein contraction. The principal
term becomes the matrix pairing of the two connection slices. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

def symbol (v : Vec ℝ) (A : Tensor ℝ) : Connection ℝ :=
  fun i j k => v i * A j k

def linear (v : Vec ℝ) (A : Tensor ℝ) : Connection ℝ :=
  first (1/2) (symbol v A)

def Normal (v : Vec ℝ) (A : Tensor ℝ) : Prop := ∀ j, ∑ i, v i * A i j = 0

def block (F G : Connection ℝ) : Tensor ℝ :=
  fun i j => pair (slice F i) (transpose (slice G j))

theorem linear_sym (v : Vec ℝ) {A : Tensor ℝ} (ha : Sym A) (k : I) :
    Sym (linear v A k) := by
  intro i j
  simp only [linear,first,symbol]
  rw [ha j i]
  ring

theorem linear_trace (v : Vec ℝ) {A : Tensor ℝ} (ha : Sym A) (ht : diag A = 0) (k : I) :
    trace (linear v A) k = 0 := by
  have h : ∀ i, linear v A i k i = (v k/2) * A i i := by
    intro i
    simp only [linear,first,symbol]
    rw [ha k i]
    ring
  simp only [trace,slice,diag,h,← mul_sum]
  rw [show ∑ i, A i i = 0 from ht, mul_zero]

theorem linear_top {v : Vec ℝ} {A : Tensor ℝ} (ha : Sym A) (ht : diag A = 0)
    (hn : Normal v A) (k : I) : pair delta (linear v A k) = 0 := by
  rw [pair_delta,diag]
  simp only [linear,first,symbol,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← mul_sum]
  simp_rw [ha k _]
  rw [hn k,show ∑ i, A i i = 0 from ht]
  ring

theorem contract_block (D : Tensor ℝ) (F G : Connection ℝ) (hg : ∀ k, Sym (G k))
    (h : ∀ k, trace F k * pair D (G k) = 0) :
    contract D F G = pair D (block F G) := by
  simp only [contract,pair_sub,pair_mul,h,sub_zero]
  simp only [pair, act,slice,block,transpose,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [hg l k j]

theorem block_flip (F G : Connection ℝ) : block G F = transpose (block F G) := by
  funext i j
  change pair (slice G i) (transpose (slice F j)) =
    pair (slice F j) (transpose (slice G i))
  rw [pair_transpose,pair_comm]

theorem normal_dot {v : Vec ℝ} {A : Tensor ℝ} (ha : Sym A) (hn : Normal v A) (k : I) :
    dot v (A k) = 0 := by
  simp only [dot,ha k _]
  exact hn k

theorem normal_pair {v : Vec ℝ} {A : Tensor ℝ} (ha : Sym A) (hn : Normal v A)
    (x : Vec ℝ) : pair A (outer x v) = 0 := by
  have e : applyVec A v = 0 := by
    funext i
    simp only [applyVec,ha i _,mul_comm _ (v _)]
    exact hn i
  rw [pair_outer,e]
  simp [dot]

theorem outer_flip (x y : Vec ℝ) : transpose (outer x y) = outer y x := by
  funext i j
  exact mul_comm _ _

theorem outer_outer (x y z w : Vec ℝ) : pair (outer x y) (outer z w) = dot x z * dot y w := by
  simp only [pair,outer,dot]
  rw [sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem linear_slice (v : Vec ℝ) {A : Tensor ℝ} (ha : Sym A) (i : I) :
    slice (linear v A) i =
      (1/2 : ℝ) • (v i • A + outer (A i) v - outer v (A i)) := by
  funext k l
  simp only [slice,linear,first,symbol,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,outer]
  rw [ha k i]
  ring

#print axioms contract_block
#print axioms linear_slice
end Collinear
end ADM.Quantum.EinsteinVertex
