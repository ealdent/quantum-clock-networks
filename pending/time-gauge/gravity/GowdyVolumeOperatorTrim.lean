import GowdyVolumeOperatorBase

/-! # Simultaneous approximation in the graph norm

The same multiplier removes the frequencies at distance less than
1/(n+1) from zero and beyond distance n from zero. No convergence of
the divided packets is required or asserted.
-/
noncomputable section
namespace ADM.Gowdy.VolumeOperator
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeFlow VolumeTrace VolumeCurrent
open ArealFree (W)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {x y z w : Kin E}

def trim (n : ℕ) : Kin E →L[ℂ] Kin E :=
  (cut (n:ℝ)).comp (ArealWindow.event (ArealWindow.lastEvent (1 / ((n:ℝ)+1))))

theorem trim_eq (n : ℕ) (x : Kin E) :
    trim n x = cut (n:ℝ) (VolumeShift.cutoff n x) := rfl

theorem trim_core (n : ℕ) (x : Kin E) : trim n x ∈ core := by
  obtain ⟨z,hz⟩ := VolumeShift.cutoff_divide n x
  exact ⟨cut (n:ℝ) z,cut_times (n:ℝ) hz,(n:ℝ),Nat.cast_nonneg _,cut_band _ _,cut_band _ _⟩

theorem trim_times (n : ℕ) (h : TimesK x w) : TimesK (trim n x) (trim n w) := by
  rw [trim_eq,trim_eq]
  apply cut_times
  let r : ℝ := 1 / ((n:ℝ)+1)
  unfold VolumeShift.cutoff
  filter_upwards [h,ArealWindow.event_ae (ArealWindow.lastEvent r) x,
    ArealWindow.event_ae (ArealWindow.lastEvent r) w] with k hk hx hw
  rw [hx,hw]
  by_cases he : r ≤ |k|
  · have hs : k ∈ {p : ℝ | r ≤ |p|} := he
    rw [indicator_of_mem hs,indicator_of_mem hs,hk]
  have hs : k ∉ {p : ℝ | r ≤ |p|} := he
  rw [indicator_of_notMem hs,indicator_of_notMem hs,smul_zero]

def annulus (n : ℕ) := {k : ℝ | 1 / ((n:ℝ) + 1) ≤ |k| ∧ |k| ≤ (n:ℝ)}

theorem trim_ae (n : ℕ) (x : Kin E) :
    ⇑(trim n x) =ᵐ[volume] (annulus n).indicator ⇑x := by
  rw [trim_eq,VolumeShift.cutoff]
  filter_upwards [cut_ae (n:ℝ) (VolumeShift.cutoff n x),
    ArealWindow.event_ae (ArealWindow.lastEvent (1 / ((n:ℝ)+1))) x] with k h h'
  unfold VolumeShift.cutoff at h
  rw [h]
  by_cases hu : k ∈ Icc (-(n:ℝ)) (n:ℝ)
  · rw [indicator_of_mem hu,h']
    by_cases hl : 1 / ((n:ℝ) + 1) ≤ |k|
    · rw [indicator_of_mem (show k ∈ {p : ℝ | 1 / ((n:ℝ)+1) ≤ |p|} from hl),
        indicator_of_mem (show k ∈ annulus n from ⟨hl,abs_le.mpr hu⟩)]
    rw [indicator_of_notMem (show k ∉ {p : ℝ | 1 / ((n:ℝ)+1) ≤ |p|} from hl),
      indicator_of_notMem (show k ∉ annulus n from fun hm => hl hm.1)]
  rw [indicator_of_notMem hu,
    indicator_of_notMem (show k ∉ annulus n from fun hm => hu (abs_le.mp hm.2))]

theorem trim_tendsto (x : Kin E) : Tendsto (fun n => trim n x) atTop (𝓝 x) := by
  refine VolumeShift.strong (fun n => trim_ae n x) ?_ ?_
  · intro n
    exact Eventually.of_forall fun k => norm_indicator_le_norm_self _ _
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not,setOf_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (0:ℝ))
  filter_upwards [hne] with k hk
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (abs_pos.mpr hk)), tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop |k|)] with n hn hm
  exact (indicator_of_mem (show k ∈ annulus n from ⟨hn.le,hm⟩) _).symm

theorem core_approx (h : TimesK x w) :
    (∀ n, trim n x ∈ core ∧ trim n w ∈ core ∧ TimesK (trim n x) (trim n w)) ∧
    Tendsto (fun n => (trim n x,trim n w)) atTop (𝓝 (x,w)) :=
  ⟨fun n => ⟨trim_core n x,trim_core n w,trim_times n h⟩,
    (trim_tendsto x).prodMk_nhds (trim_tendsto w)⟩

#print axioms trim
#print axioms trim_eq
#print axioms trim_core
#print axioms trim_times
#print axioms annulus
#print axioms trim_ae
#print axioms trim_tendsto
#print axioms core_approx

end ADM.Gowdy.VolumeOperator
