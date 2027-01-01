import TensorCubicVertex

/-! # A frequency-uniform bound for the spatial kernel without choosing a polarization frame -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
variable {Z : Type} [TopologicalSpace Z] {A : Z → Tensor ℝ} {H K : Z → Connection ℝ}

theorem contract_cont (a : Continuous A) (b : Continuous H) (c : Continuous K) :
    Continuous (fun z => EinsteinVertex.contract (A z) (H z) (K z)) := by
  simp_rw [EinsteinVertex.contract_eq]
  fun_prop

theorem first_cont (b : Continuous H) : Continuous (fun z => EinsteinVertex.first (1/2:ℝ) (H z)) := by
  unfold EinsteinVertex.first
  fun_prop

theorem cross_cont (a : Continuous A) (b : Continuous H) :
    Continuous (fun z => EinsteinVertex.cross (1/2:ℝ) (A z) (H z)) := by
  apply Continuous.sub
  · apply first_cont
    unfold squareJet act
    fun_prop
  · have e := first_cont b
    unfold EinsteinVertex.raised
    fun_prop

theorem kernel_cont (a : Continuous A) (b : Continuous H) (c : Continuous K) :
    Continuous (fun z => EinsteinVertex.kernel (1/2:ℝ) (A z) (H z) (K z)) :=
  ((contract_cont a.neg (first_cont b) (first_cont c)).add
    (contract_cont continuous_const (cross_cont a b) (first_cont c))).add
    (contract_cont continuous_const (first_cont b) (cross_cont a c))

theorem kernel_bound : ∃ C : ℝ, 0 < C ∧
    ∀ A : Tensor ℝ, ‖A‖ ≤ 2 → ∀ H K : Connection ℝ, ‖H‖ ≤ 2 → ‖K‖ ≤ 2 →
      |EinsteinVertex.kernel (1/2:ℝ) A H K| ≤ C := by
  let X := Tensor ℝ × Connection ℝ × Connection ℝ
  have hc := kernel_cont (Z := X) continuous_fst continuous_snd.fst continuous_snd.snd
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:X) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|+1,by positivity,fun A a H K h k => ?_⟩
  have m : (A,H,K) ∈ Metric.closedBall (0:X) 2 := by
    simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ⟨a,h,k⟩
  exact (hC _ m).trans ((le_abs_self C).trans (by linarith))

theorem pol_bound {p : Lattice} (hp : p ≠ 0) (i : Fin 2) : ‖pol p i‖ ≤ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  intro j
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  intro l
  have h : (pol p i j l)^2 ≤ 2 := by
    rw [← pol_norm hp i,pair]
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, pol p i a b * pol p i a b)
      (fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _) (Finset.mem_univ j))
    rw [sq]
    exact Finset.single_le_sum (f := fun b => pol p i j b * pol p i j b)
      (fun b _ => mul_self_nonneg _) (Finset.mem_univ l)
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith) (by norm_num)

#print axioms kernel_bound
#print axioms pol_bound

end Window

end ADM.Quantum.HJ.TensorCubic
