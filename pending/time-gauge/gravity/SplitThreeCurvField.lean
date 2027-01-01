import SplitThreeCurvTrace

/-! # A discrete divergence identity for the seventh trace coefficient -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000


variable {n : ℕ}

def metricGrid (x : Raw n) (i j : I) : Cell n → ℝ :=
  (1/2:ℝ) • (fields x ((i,j),false) + fields x ((j,i),false))

theorem metricGrid_sym (x : Raw n) (i j : I) : metricGrid x i j = metricGrid x j i := by
  rw [metricGrid,metricGrid,add_comm]

theorem metricGrid_diag (x : Raw n) (i : I) :
    metricGrid x i i = fields x ((i,i),false) := by
  funext s
  simp only [metricGrid,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

theorem read_ddq (x : Raw n) (s : Cell n) (a b i j : I) :
    read x s (ddq a b i j) = gridDiff n a r1 (gridDiff n b r1 (metricGrid x i j)) s := by
  change read x s (.coeff (half R)) *
    (gridDiff n a r1 (gridDiff n b r1 (fields x ((i,j),false))) s +
      gridDiff n a r1 (gridDiff n b r1 (fields x ((j,i),false))) s) = _
  simp only [read_half,metricGrid,map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]

private theorem read_firstDE (x : Raw n) (s : Cell n) (a l i j : I) :
    read x s (firstDE a l i j) = (1/2:ℝ) *
      (read x s (ddq a i l j) + read x s (ddq a j l i) - read x s (ddq a l i j)) := by
  rw [←read_half x s]
  rfl

private theorem regroup (D : I → I → I → I → ℝ) (symm : ∀ a b i j, D a b i j = D a b j i) :
    -(∑ i, ∑ k, (1/2 * (D k i k i + D k i k i - D k k i i) -
      1/2 * (D i i k k + D i k k i - D i k i k))) =
      ∑ i, ∑ k, (D i i k k - D k i k i) := by
  have hh (i k : I) : 1/2 * (D k i k i + D k i k i - D k k i i) -
      1/2 * (D i i k k + D i k k i - D i k i k) =
      D k i k i - (1/2 * D k k i i + 1/2 * D i i k k) := by
    rw [symm i k k i]
    ring
  simp only [hh,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [show (∑ i, ∑ k, D k k i i) = ∑ i, ∑ k, D i i k k from Finset.sum_comm]
  ring

theorem curvature_field (x : Raw n) :
    curvature7 x = ∑ i, ∑ k,
      (gridDiff n i r1 (gridDiff n i r1 (metricGrid x k k)) -
       gridDiff n k r1 (gridDiff n i r1 (metricGrid x k i))) := by
  funext s
  simp only [curvature7,read_firstDE,read_ddq,Finset.sum_apply,Pi.sub_apply]
  exact regroup (fun a b i j => gridDiff n a r1 (gridDiff n b r1 (metricGrid x i j)) s)
    (fun _ _ i j => by dsimp only; rw [metricGrid_sym x i j])

/-- Both centered derivatives move onto the lapse with a positive overall sign. -/
theorem curvature_mean (x : Raw n) (w : Cell n → ℝ) :
    mean n (w * curvature7 x) =
      ∑ i, ∑ k, (mean n (gridDiff n i r1 (gridDiff n i r1 w) * metricGrid x k k) -
                 mean n (gridDiff n i r1 (gridDiff n k r1 w) * metricGrid x k i)) := by
  simp only [curvature_field,Finset.mul_sum,mul_sub,map_sum,map_sub,mean_gridDiff,neg_neg]

#print axioms metricGrid
#print axioms metricGrid_sym
#print axioms metricGrid_diag
#print axioms read_ddq
#print axioms curvature_field
#print axioms curvature_mean
end ADM.Split.Three
