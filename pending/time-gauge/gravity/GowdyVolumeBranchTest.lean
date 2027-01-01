import GowdyVolumeSequence

/-! # One sharp test can distinguish two displacements

At any chosen threshold c, normalize the indicator of the half-open
interval between the two pulled-back thresholds. The entire scalar
packet is rejected by the smaller displacement and accepted by the
larger one. -/
noncomputable section
namespace ADM.Gowdy.VolumeBranch
open Filter History VolumeProp VolumeSequence ArealWindow
open Set MeasureTheory
open VolumeRotor (unitVector unitVector_norm)
open scoped InnerProductSpace ENNReal Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

private theorem interval_vector {a b : ℝ} (h : a < b) :
    ∃ g : Weyl.H, ‖g‖ = 1 ∧ event (measurableSet_Ioi (a:=b)) g = 0 ∧
      event (measurableSet_Ioi (a:=a)) g = g := by
  have hf : volume (Ioc a b) ≠ ⊤ := by rw [Real.volume_Ioc]; finiteness
  let p : Weyl.H := indicatorConstLp 2 measurableSet_Ioc hf (1:ℂ)
  have hn : ‖p‖ = Real.sqrt (b-a) := by
    unfold p
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),
      measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr h.le),
      Real.sqrt_eq_rpow]
    simp
  have hp : p ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne (Real.sqrt_pos.2 (sub_pos.mpr h)).ne')
  have hae : ⇑p =ᵐ[volume] (Ioc a b).indicator (fun _ => (1:ℂ)) :=
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc) (hμs := hf) (c := (1:ℂ))
  have hb : event (measurableSet_Ioi (a:=b)) p = 0 := by
    apply Lp.ext
    filter_upwards [event_ae (measurableSet_Ioi (a:=b)) p,hae,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with q hq hq' hz
    rw [hq,hz,Pi.zero_apply]
    by_cases hqb : q ∈ Ioi b
    · rw [indicator_of_mem hqb,hq',indicator_of_notMem (show q ∉ Ioc a b from
        fun hm => (mem_Ioi.mp hqb).not_ge hm.2)]
    exact indicator_of_notMem hqb _
  have ha : event (measurableSet_Ioi (a:=a)) p = p := by
    apply Lp.ext
    filter_upwards [event_ae (measurableSet_Ioi (a:=a)) p,hae] with q hq hq'
    rw [hq]
    by_cases hqa : q ∈ Ioi a
    · exact indicator_of_mem hqa _
    rw [indicator_of_notMem hqa,hq',indicator_of_notMem (show q ∉ Ioc a b from
      fun hm => hqa hm.1)]
  refine ⟨unitVector p,unitVector_norm hp,?_,?_⟩
  · rw [unitVector,map_smul,hb,smul_zero]
  · rw [unitVector,map_smul,ha]

theorem above_window (d : ℝ → ℝ) (t c : ℝ) :
    window d (above t c) = Ioi (c - (d t + 3/4*t)) := by
  ext q
  change c < q + (d t + 3/4*t) ↔ c - (d t + 3/4*t) < q
  rw [sub_lt_iff_lt_add]

theorem distinguishing {d e : ℝ → ℝ} {t : ℝ} (h : d t < e t) (c : ℝ) :
    ∃ g : Weyl.H, ‖g‖ = 1 ∧ event (measurable d (above t c)) g = 0 ∧
      event (measurable e (above t c)) g = g := by
  obtain ⟨g,hg,h₀,h₁⟩ := interval_vector (show c - (e t + 3/4*t) < c - (d t + 3/4*t)
    by linarith only [h])
  refine ⟨g,hg,?_,?_⟩
  · simpa only [above_window] using h₀
  · simpa only [above_window] using h₁

theorem scalar_at {d e : ℝ → ℝ} {t : ℝ} (h : d t < e t) (c : ℝ) :
    ∃ g : Weyl.H, ‖g‖ = 1 ∧ law g (window d (above t c)) = 0 ∧
      law g (window e (above t c)) = 1 := by
  obtain ⟨g,hg,h₀,h₁⟩ := distinguishing h c
  refine ⟨g,hg,?_,?_⟩
  · rw [law_apply (measurable d _),h₀,norm_zero]
    norm_num
  · rw [law_apply (measurable e _),h₁,hg,one_pow,ENNReal.ofReal_one]

theorem scalar_test {d e : ℝ → ℝ} {t : ℝ} (h : d t < e t) :
    ∃ g : Weyl.H, ‖g‖ = 1 ∧ ∃ c : ℝ, law g (window d (above t c)) = 0 ∧
      law g (window e (above t c)) = 1 := by
  obtain ⟨g,hg,hs⟩ := scalar_at h 0
  exact ⟨g,hg,0,hs⟩

#print axioms above_window
#print axioms distinguishing
#print axioms scalar_at
#print axioms scalar_test
end ADM.Gowdy.VolumeBranch
