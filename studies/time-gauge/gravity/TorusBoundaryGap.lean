import TorusBoundaryClock

/-! # A common strict lower bound for signed action differences -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open MeasureTheory
variable {i j k : Site} {σ r t : ℝ}

def gap (u : Atlas s c) (ha : 0 < a) (i j k : Site) (σ v : ℝ) :=
  σ * cube (fun x y z => u.H (endpoint ha i j k 1 v x y z))

theorem gap_cont (hs : Signed u a i j k σ) :
    ContinuousOn (gap u hs.window.pos i j k σ) (Icc (s-a) (s+a)) := by
  let F := fun x y z v : ℝ => u.H (endpoint hs.window.pos i j k 1 v x y z)
  have hc (x y z : ℝ) : ContinuousOn (F x y z) (Icc (s-a) (s+a)) := by
    have he : Continuous (fun v => endpoint hs.window.pos i j k 1 v x y z) :=
      continuous_id.prodMk continuous_const
    exact hs.window.cont.comp (weaken.continuous.comp he).continuousOn fun v hv =>
      mem_compactSet (endpoint_mem hs.window.pos i j k
        (abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩) 1 x y z)
  have h (z : ℝ) := ((hc 1 1 z).sub (hc (-1) 1 z)).sub ((hc 1 (-1) z).sub (hc (-1) (-1) z))
  exact continuousOn_const.mul ((h 1).sub (h (-1)))

theorem gap_min (hs : Signed u a i j k σ) :
    ∃ m > 0, ∀ v ∈ Icc (s-a) (s+a), m ≤ gap u hs.window.pos i j k σ v := by
  obtain ⟨v,hv,h⟩ := isCompact_Icc.exists_isMinOn ⟨s,middle s hs.window.pos⟩ (gap_cont hs)
  exact ⟨_,cube_signed hs (r:=v) (abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩)
    (w:=1) (by simp [AntiWick.Infinite.Signal.band]),fun _ hw => h hw⟩

theorem inside {r t : ℝ} (hr : r ∈ Icc (s-a) (s+a)) (ht : t ∈ Icc (s-a) (s+a)) :
    ∀ v ∈ Icc r t, |v-s| ≤ a := by
  intro v hv
  exact abs_le.mpr ⟨by linarith [hr.1,hv.1],by linarith [ht.2,hv.2]⟩

theorem gap_integral (hs : Signed u a i j k σ)
    (hr : r ∈ Icc (s-a) (s+a)) (ht : t ∈ Icc (s-a) (s+a)) (h : r ≤ t)
    {m : ℝ} (hm : ∀ v ∈ Icc (s-a) (s+a), m ≤ gap u hs.window.pos i j k σ v) :
    (t-r) * m ≤ σ * cube (integrated u hs.window.pos r t i j k 1) := by
  let ha := hs.window.pos
  let F := fun v x y z : ℝ => u.H (endpoint ha i j k 1 v x y z)
  have hi (x y z : ℝ) : IntervalIntegrable (fun v => F v x y z) volume r t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h]
    have he : Continuous (fun v => endpoint ha i j k 1 v x y z) :=
      continuous_id.prodMk continuous_const
    exact hs.window.cont.comp (weaken.continuous.comp he).continuousOn
      fun v hv => mem_compactSet (endpoint_mem ha i j k (inside hr ht v hv) 1 x y z)
  have hw : Icc r t ⊆ Icc (s-a) (s+a) := Icc_subset_Icc hr.1 ht.2
  have hh := intervalIntegral.integral_mono_on (μ:=volume) h
    (intervalIntegrable_const (c:=m)) (ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le h]; exact (gap_cont hs).mono hw)) (fun _ hv => hm _ (hw hv))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  change _ ≤ ∫ v in r..t, σ * cube (F v) at hh
  rw [intervalIntegral.integral_const_mul,cube_integral F hi] at hh
  exact hh

#print axioms gap_min
#print axioms gap_integral

end ADM.Quantum.TorusAtlas.Clip.Boundary
