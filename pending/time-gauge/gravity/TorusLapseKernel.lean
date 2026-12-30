import TorusLapseEstimate

/-! # The only smooth homogeneous metric gauge freedom is translation -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
open LatticeGauge (parts strain_eq complete square normSq positive compare)
open Finset
variable {h Z : Tensor R}
variable {f : R} {X : Vec R} {n : ℝ}

theorem zero_energy (he : energy f X = 0) : f = 0 ∧ ∀ i j, chart.d i (X j) = 0 := by
  rw [energy,density,map_add] at he
  have h₀ := square f
  have h₁ := normSq (JX X)
  refine ⟨avg_square _ (by rw [← sq]; linarith),fun i j => avg_square _ ?_⟩
  have h : avg (chart.d i (X j) * chart.d i (X j)) ≤ avg (pair (JX X) (JX X)) := by
    simp only [pair,JX,jac,map_sum,← sq]
    exact (single_le_sum (f := fun k => avg ((chart.d i (X k))^2))
      (fun _ _ => square _) (mem_univ j)).trans
      (single_le_sum (f := fun l => ∑ k, avg ((chart.d l (X k))^2))
        (fun _ _ => sum_nonneg fun _ _ => square _) (mem_univ i))
  rw [← sq] at h ⊢
  linarith [square (chart.d i (X j))]

/-- Constant shifts transport the TT perturbation within the same slice. -/
theorem constant_rate (hh : Free h) (hx : ∀ i j, chart.d i (X j) = 0) (Z : Tensor R) :
    Free (metricRate h Z 0 X) := by
  have e : metricRate h Z 0 X = flow chart X h := by
    funext i j
    simp [metricRate,flatGauge,perturbation,strain_entry,hx,lie,flow,Electric.Chart.dir]
  rw [e]
  refine ⟨fun i j => congrArg _ (hh.sym i j),flow_trace_free hh X,?_⟩
  funext j
  have he : ∑ i, chart.d i (h i j) = (0 : R) := congrFun hh.div j
  change ∑ i, chart.d i (chart.dir X (h i j)) = (0:R)
  simp only [d_dir,jac,hx,zero_mul,sum_const_zero,add_zero]
  rw [← dir_sum,he]
  simp [Electric.Chart.dir]

theorem kernel (hh : Free h) (hn : 0 ≤ n) (hs : 297*n < 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n) :
    Free (metricRate h Z f X) ↔ f = 0 ∧ ∀ i j, chart.d i (X j) = 0 := by
  constructor
  · intro ht
    have he := operator_estimate hh hn hs.le ha hz f X ht
    rw [sub_self,pair_zero,map_zero] at he
    apply zero_energy
    have hp := sq_pos_of_pos (sub_pos.mpr hs)
    exact le_antisymm (nonpos_of_mul_nonpos_right he hp) (energy_nonneg f X)
  · rintro ⟨rfl,hx⟩
    exact constant_rate hh hx _

def output (h Y Z : Tensor R) (f : R) (X : Vec R) := metricRate h Z f X + Y

theorem output_eq (h Y Z : Tensor R) (f : R) (X : Vec R) :
    output h Y Z f X = f • (delta : Tensor R) + lie chart X delta + Y +
      f • Z + lie chart X h := by
  rw [output,metricRate,perturbation,flatGauge,strain]
  abel

theorem estimated (hh : Free h) (hn : 0 ≤ n) (hs : 297*n ≤ 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n) {Y : Tensor R}
    (ht : Free (output h Y Z f X)) :
    (1 - 297*n)^2 * energy f X ≤ avg (pair Y Y) := by
  have he := operator_estimate hh hn hs ha hz f X ht
  have e : metricRate h Z f X - output h Y Z f X = (-1:ℝ) • Y := by
    rw [output]
    have hh : (-1:ℝ) • Y = -Y := by
      funext i j; apply eval_ext; intro x; simp
    rw [hh]
    abel
  rw [e,LatticeLift.rate_pair,LatticeLift.pair_rate,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,neg_one_mul,neg_one_mul,neg_neg] at he
  exact he

#print axioms kernel
#print axioms estimated
end ADM.Quantum.TorusLapse
