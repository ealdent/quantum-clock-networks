import SplitTraceWaveKinetic

/-! # Exact change in the uniform normal for an arbitrary axial wave profile -/
noncomputable section
namespace ADM.Split.TraceWave
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open Dispersion (Nonalias cosMode oldSq newSq Second)
open FlatPair (pol)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

open Dispersion (detQ Axial SecondAlong normalWith)
open FlatPair (difference)

variable (u v : Cell n → ℝ) {J : Cell n → ℝ} {P : Tensor ℝ} {L : Second}

/-- The factor multiplying the square of the path parameter at a site. -/
def density (J : Cell n → ℝ) (P : Tensor ℝ) (t : ℝ) (x : Cell n) : ℝ :=
  kineticAt (t * u x) ((v x/2) • pol + P) -
    2 * u x * (detQ (t * u x))^2 * J x -
    detQ (t * u x) * (3/2 + (t * u x)^2/2) * difference r1 0 u x * difference r2 0 u x

theorem site (hu : Axial u) (hP : Sym P) (hL : MetricSecond L) (hJ : SecondAlong L u v J)
    (x : Cell n) (t : ℝ) :
    read (line (diagStep n) (withMomentum u v P) t) x (normalWith L) =
      t^2 * density u v J P t x := by
  rw [normalWith,read_mul,read_coeff,map_one,one_mul,read_add,line_kinetic u v hP,
    (same_line u v P t).potential hL,(Dispersion.line_data u v hu hJ x t).potential_exact,
    density]
  ring

theorem line_total (hu : Axial u) (hP : Sym P) (hL : MetricSecond L) (hJ : SecondAlong L u v J)
    (t : ℝ) :
    (grid n (normalWith L)).eval (line (diagStep n) (withMomentum u v P) t) =
      t^2 * mean n (density u v J P t) := by
  change _ = t^2 • mean n (density u v J P t)
  rw [←map_smul]
  simp only [grid,Block.eval_scale,Block.eval_collect,eval_expand,mean_eq,Pi.smul_apply,smul_eq_mul]
  exact congrArg ((count n)⁻¹ * ·) (sum_congr rfl fun x _ => site u v hu hP hL hJ x t)

private theorem density_continuous (J : Cell n → ℝ) (P : Tensor ℝ) (x : Cell n) :
    Continuous (fun t => density u v J P t x) := by
  have hk : Continuous (fun t => kineticAt (t * u x) ((v x/2) • pol + P)) :=
    (kineticAt_continuous _).comp (continuous_id.mul continuous_const)
  unfold density detQ
  fun_prop

private theorem density_zero (J : Cell n → ℝ) (P : Tensor ℝ) :
    density u v J P 0 =
      (fun x => v x^2 / 2 - 2 * u x * J x -
        3 / 2 * difference r1 0 u x * difference r2 0 u x) +
      (fun _ => energy P) + (P 1 1 - P 2 2) • v := by
  funext x
  simp only [density,zero_mul,kineticAt_zero,energy_wave,detQ,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Only the mean of the momentum profile couples to the homogeneous tensor. -/
theorem quadratic_change (hu : Axial u) (hP : Sym P) (hL : MetricSecond L)
    (hJ : SecondAlong L u v J) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalWith L))).eval (withMomentum u v P) =
    (FlatPair.degree (diagStep n) 2 (grid n (normalWith L))).eval (Dispersion.direction u v) +
      energy P + (P 1 1 - P 2 2) * mean n v := by
  have hc : ContinuousAt (fun t => mean n (density u v J P t)) 0 := by
    simp only [mean_eq]
    exact (continuous_const.mul (continuous_finset_sum _ fun x _ =>
      density_continuous u v J P x)).continuousAt
  rw [Dispersion.quadratic_of_line _ _ _ hc (line_total u v hu hP hL hJ),
    density_zero,map_add,map_add,map_smul,smul_eq_mul,Dispersion.mean_const,
    Dispersion.quadraticWith _ _ hu hJ]

theorem trace_change (hu : Axial u) (τ : ℝ) (hL : MetricSecond L) (hJ : SecondAlong L u v J) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalWith L))).eval (direction u v τ) =
    (FlatPair.degree (diagStep n) 2 (grid n (normalWith L))).eval (Dispersion.direction u v) -
      3 * τ^2 / 2 := by
  rw [direction,quadratic_change u v hu (trace_sym τ) hL hJ,energy_trace]
  simp [delta,sub_eq_add_neg]

#print axioms density
#print axioms site
#print axioms line_total
#print axioms quadratic_change
#print axioms trace_change
end ADM.Split.TraceWave
