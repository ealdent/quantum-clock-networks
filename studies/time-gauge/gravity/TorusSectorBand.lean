import TorusSectorRadius

/-! # Continuous functions of the radii in a finite band -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

variable {ι : Type} [Fintype ι] (F : ι → AllMode)

structure Band (ι : Type) [Fintype ι] where
  f : (ι → ℝ) → ℝ
  cont : Continuous f
  range : ∀ z, f z ∈ Icc (0:ℝ) 1

variable (g : Band ι)

def Band.read : Test where
  f z := g.f (rad F z)
  cont := g.cont.comp (rad_cont F)
  bounded := ⟨1,fun z => (abs_of_nonneg (g.range _).1).trans_le (g.range _).2⟩
  inv j t z := by simp only [rad_turn]

def excess (ι : Type) [Fintype ι] (B : ℝ) : Band ι where
  f z := min 1 (max 0 (‖z‖-B))
  cont := by fun_prop
  range z := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem bound_exists (hc : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ‖rad F z‖ ≤ B := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (rad_cont F).continuousOn
  exact ⟨|M|,abs_nonneg M,fun z hz => (hM z hz).trans (le_abs_self M)⟩

theorem excess_small (hp : Supported K ψ) (hb : ∀ z ∈ K, ‖rad F z‖ ≤ B) :
    Tendsto (((excess ι B).read F).eval ψ) (𝓝[>] 0) (𝓝 0) := by
  refine hp.zero _ (fun z => ((excess ι B).range _).1) (fun z hz => ?_)
  exact (congrArg (min (1:ℝ)) (max_eq_left (sub_nonpos.mpr (hb z hz)))).trans
    (min_eq_right zero_le_one)

theorem Band.smooth_bound {ε : ℝ} (he : 0 < ε) (B : ℝ) :
    ∃ d > 0, ∀ z w, dist z w < d →
      |g.f z - g.f w| ≤ ε + (excess ι B).f z := by
  have hc := (isCompact_closedBall (0:ι → ℝ) (B+2)).uniformContinuousOn_of_continuous g.cont.continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hc ε he
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,fun z w hd => ?_⟩
  by_cases hz : ‖z‖ ≤ B+1
  · have h0 : z ∈ Metric.closedBall (0 : ι → ℝ) (B+2) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      linarith
    have h1 : w ∈ Metric.closedBall (0 : ι → ℝ) (B+2) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      have h := dist_triangle w z 0
      rw [dist_zero_right,dist_zero_right,dist_comm w z] at h
      linarith [(lt_min_iff.mp hd).1]
    rw [← Real.dist_eq]
    exact (hu z h0 w h1 (lt_min_iff.mp hd).2).le.trans
      (le_add_of_nonneg_right ((excess ι B).range z).1)
  have h1 : (excess ι B).f z = 1 := min_eq_left (le_max_of_le_right (by linarith))
  rw [h1,abs_le]
  constructor <;> linarith [(g.range z).1,(g.range z).2,(g.range w).1,(g.range w).2]

#print axioms bound_exists
#print axioms excess_small
#print axioms Band.smooth_bound

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
