import TorusMotionFlowReadout
import TorusGravitonSampleUniform

/-! # A finite physical measurement and calibration error -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff InnerProductSpace
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Localized Initialized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

open TorusAtlas.Homogeneous (Clock signal initialSpeed)
open Osgood.Pair
variable {j : Fin 5} {p r R ξ h δ η : ℝ} {n : ℕ} {Y : ↥neutral}

namespace Readout

/-- One physical POVM with n+1 possible outcomes. -/
def measurement (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ) (n : ℕ) :=
  Sample.measurement (meter a ρ j h) n

theorem povm (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ) (n : ℕ) :
    Sample.IsPOVM (measurement a ρ j h n) :=
  Sample.povm (hermitian _ _ _ _) (contraction _ _ _ _) n

/-- The calibration table uses only the known trajectory, chart radius,
observation window and resolution. It is independent of the unknown time. -/
def report (u : Atlas s c) (a T : ℝ) (γ : ℝ → TorusAtlas.State) (j : Fin 5)
    (n : ℕ) (k : Fin (n+1)) :=
  decode T (pointer u a γ j) (Sample.raw n k)

theorem report_inside (q : Segment u a T ε γ) (j : Fin 5) (n : ℕ) (k : Fin (n+1)) :
    |report u a T γ j n k| ≤ T :=
  (decode_spec q.time (pointer_cont q j) _).1

def risk (u : Atlas s c) (a T : ℝ) (γ : ℝ → TorusAtlas.State) (j : Fin 5)
    (ρ : TorusQuantum.Width) (h : ℝ) (n : ℕ) (Y : ↥neutral) (t : ℝ) :=
  ∑ k, (report u a T γ j n k - t)^2 * Sample.prob (meter a ρ j h) n Y k

def bad (u : Atlas s c) (a T : ℝ) (γ : ℝ → TorusAtlas.State) (j : Fin 5)
    (n : ℕ) (t η : ℝ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun k => η ≤ |report u a T γ j n k - t|

def failure (u : Atlas s c) (a T : ℝ) (γ : ℝ → TorusAtlas.State) (j : Fin 5)
    (ρ : TorusQuantum.Width) (h : ℝ) (n : ℕ) (Y : ↥neutral) (t η : ℝ) :=
  Sample.ev Y (Sample.event (meter a ρ j h) n (bad u a T γ j n t η))

theorem born (u : Atlas s c) (a T : ℝ) (γ : ℝ → TorusAtlas.State) (j : Fin 5)
    (ρ : TorusQuantum.Width) (h : ℝ) (n : ℕ) (Y : ↥neutral) (t η : ℝ) :
    failure u a T γ j ρ h n Y t η =
      ∑ k ∈ bad u a T γ j n t η, (⟪Y,measurement a ρ j h n k Y⟫_ℂ).re :=
  Sample.event_born _ _ _ _

theorem failure_range (u : Atlas s c) (a T : ℝ) (γ : ℝ → TorusAtlas.State) (j : Fin 5)
    (ρ : TorusQuantum.Width) (h : ℝ) (n : ℕ) (hY : ‖Y‖ = 1) (t η : ℝ) :
    failure u a T γ j ρ h n Y t η ∈ Icc 0 1 := by
  simpa only [hY,one_pow] using Sample.event_range (hermitian a ρ j h) (contraction a ρ j h)
    n Y (bad u a T γ j n t η)

/-- Both sources of estimation error appear explicitly. The first is the
true propagated residual and the second is finite readout resolution. -/
theorem risk_bound (q : Segment u a T ε γ) (ha : 0 < a) (hc : Clock u j p ξ γ)
    (hm : T < ξ) (ht : |t| ≤ T) (hn : 0 < n) (hY : ‖Y‖ = 1) :
    (speed u a j p / 2)^2 * risk u a T γ j ρ h n Y t ≤
      ‖meter a ρ j h Y - (pointer u a γ j t:ℂ) • Y‖^2 + 1/(n:ℝ) := by
  refine le_trans ?_ (Sample.loss_bound (hermitian a ρ j h) hn hY (pointer u a γ j t))
  rw [risk,Finset.mul_sum,Sample.loss]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Sample.prob_nonneg (hermitian _ _ _ _)
    (contraction _ _ _ _) _ _ k)
  have hx := pow_le_pow_left₀ (mul_nonneg (half_pos (speed_pos ha hc)).le (abs_nonneg _))
    (decode_bound q ha hc hm ht (Sample.raw n k)) 2
  rwa [mul_pow,sq_abs,sq_abs] at hx

theorem failure_bound (q : Segment u a T ε γ) (ha : 0 < a) (hc : Clock u j p ξ γ)
    (hm : T < ξ) (ht : |t| ≤ T) (hn : 0 < n) (hY : ‖Y‖ = 1) (hη : 0 < η) :
    (speed u a j p / 2 * η)^2 * failure u a T γ j ρ h n Y t η ≤
      ‖meter a ρ j h Y - (pointer u a γ j t:ℂ) • Y‖^2 + 1/(n:ℝ) := by
  rw [mul_pow,mul_assoc]
  refine le_trans ?_ (risk_bound q ha hc hm ht hn hY)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [failure,Sample.event_born,Finset.mul_sum,risk]
  refine (Finset.sum_le_sum (g:=fun k => (report u a T γ j n k - t)^2 *
    Sample.prob (meter a ρ j h) n Y k) fun k hk => ?_).trans ?_
  · apply mul_le_mul_of_nonneg_right _ (Sample.prob_nonneg (hermitian _ _ _ _)
      (contraction _ _ _ _) _ _ k)
    simpa only [sq_abs] using pow_le_pow_left₀ hη.le (Finset.mem_filter.mp hk).2 2
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      mul_nonneg (sq_nonneg _) (Sample.prob_nonneg (hermitian _ _ _ _) (contraction _ _ _ _) _ _ k)

#print axioms povm
#print axioms born
#print axioms risk_bound
#print axioms failure_bound
end Readout

end ADM.Quantum.Motion
