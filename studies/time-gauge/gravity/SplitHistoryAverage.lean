import SplitHistory

/-! # Macroscopic interval averages for the same label comparison -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
open Moment (CellPoly speed variance)
open Finite (Space embed generator U normalCut realizes)
variable {f : R} {x : Space}
open MeasureTheory
attribute [local irreducible] Finite.U score

theorem score_continuous (hx : ‖x‖ = 1) (f : R) (j : ℕ) : Continuous (score f x j) := by
  have he : score f x j = fun t => 1 - ‖⟪x,U f 0 j t x⟫_ℂ‖^2 / 2 := funext (score_eq hx f j)
  have hu : Continuous fun t => U f 0 j t x :=
    ((Finite.generated f 0).pulse (fun _ => x)).continuous j
  rw [he]
  exact continuous_const.sub (((continuous_const.inner hu).norm.pow 2).div_const _)

theorem score_interval (hx : ‖x‖ = 1) (f : R) (j : ℕ) {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, score f x j t) / (b-a) =
      1 - ((∫ t in a..b, ‖⟪x,U f 0 j t x⟫_ℂ‖^2) / (b-a)) / 2 := by
  have hu : Continuous fun t => U f 0 j t x :=
    ((Finite.generated f 0).pulse (fun _ => x)).continuous j
  have hc : Continuous fun t => ‖⟪x,U f 0 j t x⟫_ℂ‖^2 / 2 :=
    ((continuous_const.inner hu).norm.pow 2).div_const _
  simp_rw [score_eq hx]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,mul_one,intervalIntegral.integral_div,
    sub_div,div_self (sub_pos.mpr hab).ne']
  ring

theorem mean_score (hf : f ≠ 0) (hx : ‖x‖ = 1) {a b : ℕ → ℝ}
    (hab : ∀ j, a j < b j) (hl : Tendsto (fun j => (b j-a j)*speed j) atTop atTop) :
    Tendsto (fun j => (∫ t in a j..b j, score f x j t) / (b j-a j)) atTop (𝓝 1) := by
  have h := Finite.fock_average hf 0 x (y:=fun _ => x) (fun _ => hx.le) hl
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).sub (h.div_const 2)
  rw [zero_div,sub_zero] at h1
  exact h1.congr' (Eventually.of_forall fun j => (score_interval hx f j (hab j)).symm)

theorem fixed_mean (hf : f ≠ 0) (hx : ‖x‖ = 1) {a b : ℝ} (hab : a < b) :
    Tendsto (fun j => (∫ t in a..b, score f x j t) / (b-a)) atTop (𝓝 1) :=
  mean_score hf hx (a:=fun _ => a) (b:=fun _ => b) (fun _ => hab)
    (Moment.speed_top.const_mul_atTop (sub_pos.mpr hab))

#print axioms score_continuous
#print axioms score_interval
#print axioms mean_score
#print axioms fixed_mean

end ADM.Split.Clock
