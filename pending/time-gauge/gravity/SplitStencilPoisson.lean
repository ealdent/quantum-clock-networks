import SplitPoisson

/-! # The actual scalar bracket, including the lattice volume normalization -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

theorem distribute (I : Finset ι) (J : Finset α) (c a b : ι → ℝ) (d p q : α → ℝ) :
    (∑ i ∈ I, c i * a i)*(∑ j ∈ J, d j * p j) -
    (∑ i ∈ I, c i * b i)*(∑ j ∈ J, d j * q j) =
    ∑ i ∈ I, ∑ j ∈ J, c i * d j * (a i*p j - b i*q j) := by
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cross_sums {β γ : Type} (I : Finset ι) (J : Finset α) (S : Finset β) (T : Finset γ)
    (f : ι → α → β → γ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ s ∈ S, ∑ t ∈ T, f i j s t) =
    ∑ s ∈ S, ∑ t ∈ T, ∑ i ∈ I, ∑ j ∈ J, f i j s t := by
  have hh (i : ι) : (∑ j ∈ J, ∑ s ∈ S, ∑ t ∈ T, f i j s t) =
      ∑ s ∈ S, ∑ t ∈ T, ∑ j ∈ J, f i j s t := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [hh]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [Fintype κ] [DecidableEq κ]
theorem eval_bracket (P Q : Chart n κ) :
    (bracket (symp n) P Q).eval = poisson P.eval Q.eval := by
  funext x
  simp only [bracket,Block.eval_collect,Block.eval_scale,eval_reduce,poisson,coord_block,
    distribute]
  simp only [Finset.mul_sum]
  rw [cross_sums]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem compiled_bracket (n : ℕ) (e f : Form κ) :
    (bracket (symp n) (grid n e) (grid n f)).eval = (e.bracket f).grid n := by
  rw [eval_bracket,eval_grid,eval_grid,Expr.grid_bracket]

#print axioms distribute
#print axioms cross_sums
#print axioms eval_bracket
#print axioms compiled_bracket

end ADM.Split
