import TorusMotionLaunch

/-! # One record reads Einstein proper time as well as log scale -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}

open TorusAtlas (Gauge gauge_exists atlas_exists)
open TorusAtlas.Homogeneous (Trajectory Clock signal proper datum datum_eq clock_exists)
open TorusAtlas.Homogeneous.Einstein
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Localized)
open Osgood Osgood.Pair
variable {j : Fin 5} {T ε η δ p t t' h : ℝ} {γ : ℝ → Input} {n : ℕ}
  {w : Window u a} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

open Readout (measurement report report_inside failure bad meter hermitian contraction)

theorem Launch.calibration (q : Launch u a j p T ε γ) (b : Gauge u) (b' : Gauge u)
    (ht : |t| ≤ T) (ht' : |t'| ≤ T) :
    |c| * |proper b' γ t' - proper b γ t| ≤ 524/125 * |t'-t| := by
  rw [show proper b' γ t' = proper b γ t' from
    q.clock.toTrajectory.proper_eq b' b 0 (q.inside ht')]
  have hr := q.inside ht'
  have hl := q.inside ht
  rcases le_total t t' with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr (q.clock.toTrajectory.proper_strict b |>.monotoneOn hl hr he)),
      abs_of_nonneg (sub_nonneg.mpr he)]
    exact (q.clock.toTrajectory.proper_bounds b hl hr he).2
  · rw [abs_sub_comm,abs_sub_comm t',
      abs_of_nonneg (sub_nonneg.mpr (q.clock.toTrajectory.proper_strict b |>.monotoneOn hr hl he)),
      abs_of_nonneg (sub_nonneg.mpr he)]
    exact (q.clock.toTrajectory.proper_bounds b hr hl he).2

/-- The same measurement and record give a log-scale reading and a geometric
proper-time reading. The latter is a table lookup calibrated by the initial
data and equations. The true reading t is used only in the scoring rule. -/
def missed (u : Atlas s c) (a T : ℝ) (γ : ℝ → Input) (j : Fin 5) (n : ℕ)
    (b : Gauge u) (t η : ℝ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun k =>
    let y := report u a T γ j n k
    η ≤ max |y-t| |clockValue u (γ y) 0 - clockValue u (γ 0) 0 - proper b γ t|

def misses (u : Atlas s c) (a T : ℝ) (γ : ℝ → Input) (j : Fin 5)
    (ρ : TorusQuantum.Width) (h : ℝ) (n : ℕ) (Y : ↥neutral) (b : Gauge u) (t η : ℝ) :=
  Sample.ev Y (Sample.event (meter a ρ j h) n (missed u a T γ j n b t η))

theorem misses_born (b : Gauge u) (Y : ↥neutral) :
    misses u a T γ j ρ h n Y b t η =
      ∑ k ∈ missed u a T γ j n b t η, (⟪Y,measurement a ρ j h n k Y⟫_ℂ).re :=
  Sample.event_born _ _ _ _

def precision (c η : ℝ) := min η (|c| * η / (524/125))

theorem precision_pos (hc : c ≠ 0) (hη : 0 < η) : 0 < precision c η :=
  lt_min hη (by positivity)

theorem Launch.compare (q : Launch u a j p T ε γ) (b : Gauge u)
    (Y : ↥neutral) (ht : |t| ≤ T) :
    misses u a T γ j ρ h n Y b t η ≤ failure u a T γ j ρ h n Y t (precision c η) := by
  rw [misses,Readout.failure,Sample.event_born,Sample.event_born]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ =>
    Sample.prob_nonneg (hermitian _ _ _ _) (contraction _ _ _ _) _ _ k
  intro k hk
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt fun he => ?_⟩
  have hp := report_inside q.segment j n k
  have htime := q.calibration b b ht hp
  have hb := (lt_div_iff₀ (by norm_num : (0:ℝ) < 524/125)).mp (lt_min_iff.mp he).2
  rw [mul_comm _ (524/125:ℝ)] at hb
  have hproper := lt_of_mul_lt_mul_left (htime.trans_lt hb) (abs_nonneg c)
  have hn := (Finset.mem_filter.mp hk).2
  dsimp only at hn
  rw [elapsed q.clock b (q.inside hp)] at hn
  exact (not_lt_of_ge hn) (max_lt (lt_min_iff.mp he).1 hproper)

#print axioms Launch.calibration
#print axioms misses_born
#print axioms precision_pos
#print axioms Launch.compare

end ADM.Quantum.Motion
