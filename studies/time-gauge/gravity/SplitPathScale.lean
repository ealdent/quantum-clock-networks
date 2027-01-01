import SplitPathCompose

/-! # Time weights and lapse weights agree at every cutoff -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter Finset
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open SplitLimit


theorem normal_smul (a : ℝ) (f : R) (j : ℕ) :
    W.action (normal (a • f)) j = (a:ℂ) • W.action (normal f) j := by
  simp only [W.action,grid,Block.wick_scale,Block.wick_collect,Moment.local_weight,sample,
    map_smul,smul_eq_mul,Complex.ofReal_mul,Finset.smul_sum,smul_smul]
  apply sum_congr rfl
  intro k _
  rw [mul_left_comm]

theorem generator_smul (a : ℝ) (f : R) (j : ℕ) :
    generator embed (a • f) j = (a:ℂ) • generator embed f j := by
  apply ContinuousLinearMap.ext
  exact fun x => realizes.dense.induction_on (p:=fun w => generator embed (a • f) j w =
    ((a:ℂ) • generator embed f j) w) x
    (isClosed_eq (generator embed (a • f) j).continuous
      ((a:ℂ) • generator embed f j).continuous)
    (fun u => by
      dsimp only
      rw [ContinuousLinearMap.smul_apply,generator_test realizes,generator_test realizes]
      simp only [normalCut,FiniteCut.compress,normal_smul,mul_smul_comm,smul_mul_assoc,
        LinearMap.smul_apply,map_smul])

theorem D_kick (f : R) (j : ℕ) (t : ℝ) :
    D f j t = Slice.kick (t / speed j) (-generator embed f j) := by
  simp only [D,U,evolution,FiniteCut.flow,Pi.zero_apply,Complex.ofReal_zero,zero_smul,
    zero_sub,generator]

theorem D_smul (a : ℝ) (f : R) (j : ℕ) (t : ℝ) :
    D (a • f) j t = D f j (a*t) := by
  rw [D_kick,D_kick,generator_smul,←smul_neg,Slice.kick,Slice.kick,smul_smul]
  congr 2
  simp only [Complex.ofReal_div,Complex.ofReal_mul]
  ring

theorem D_zero (j : ℕ) (t : ℝ) : D 0 j t = 1 := by
  simpa only [zero_smul,zero_mul,(D_law 0 j).zero] using D_smul 0 0 j t

theorem compose_time (f g : R) (s t : ℝ) (x : Space) :
    Tendsto (fun j => ‖D f j s (D g j t x) - D (s • f + t • g) j 1 x‖)
      atTop (𝓝 0) := by
  simpa only [D_smul,mul_one] using compose (s • f) (t • g) x

#print axioms normal_smul
#print axioms generator_smul
#print axioms D_kick
#print axioms D_smul
#print axioms D_zero
#print axioms compose_time
end ADM.Split.Finite
