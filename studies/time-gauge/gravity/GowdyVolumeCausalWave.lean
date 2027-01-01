import GowdyVolumeCausalLimit

/-! # A scalar pulse strictly between two characteristic cuts -/
noncomputable section
namespace ADM.Gowdy.VolumeCausal
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {a b c d : ℝ}
open VolumeSequence VolumeChannel
open ArealFourier (tensor)
variable (A : Model E)

open VolumeRotor (unitVector unitVector_norm)

theorem gap_wave (h : c-3/4*a < d-3/4*b) :
    ∃ g : Weyl.H, ‖g‖ = 1 ∧
      event (measurable 0 (above a c)) g = g ∧ event (measurable 0 (above b d)) g = 0 := by
  let I := Ioo (c-3/4*a) (d-3/4*b)
  have hi : MeasurableSet I := measurableSet_Ioo
  have hf : volume I ≠ ⊤ := by unfold I; rw [Real.volume_Ioo]; finiteness
  let x : Weyl.H := indicatorConstLp 2 hi hf (1:ℂ)
  have hx : 0 < ‖x‖ := by
    unfold x
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,Real.volume_real_Ioo]
    exact Real.rpow_pos_of_pos (lt_max_of_lt_left (sub_pos.mpr h)) _
  have he : ⇑x =ᵐ[volume] I.indicator (fun _ => (1:ℂ)) :=
    indicatorConstLp_coeFn (p := 2) (hs := hi) (hμs := hf) (c := (1:ℂ))
  have hy : event (measurable 0 (above a c)) x = x := by
    apply Lp.ext
    filter_upwards [event_ae (measurable 0 (above a c)) x,he] with q hq hq'
    rw [hq]
    by_cases ht : q ∈ I
    · exact indicator_of_mem (show q ∈ VolumeSequence.window 0 (above a c) by
        change c < q + ((0:ℝ) + 3/4*a)
        linarith [show c-3/4*a < q from ht.1]) _
    · by_cases hh : q ∈ VolumeSequence.window 0 (above a c) <;> simp [hh,hq',ht]
  have hz : event (measurable 0 (above b d)) x = 0 := by
    apply Lp.ext
    filter_upwards [event_ae (measurable 0 (above b d)) x,he,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with q hq hq' h0
    rw [hq,h0,Pi.zero_apply]
    by_cases ht : q ∈ VolumeSequence.window 0 (above b d)
    · rw [indicator_of_mem ht,hq',indicator_of_notMem]
      intro hi'
      change d < q + ((0:ℝ) + 3/4*b) at ht
      linarith [show q < d-3/4*b from hi'.2]
    · exact indicator_of_notMem ht _
  exact ⟨unitVector x,unitVector_norm (norm_pos_iff.mp hx),
    by rw [unitVector,map_smul,hy],by rw [unitVector,map_smul,hz,smul_zero]⟩

#print axioms gap_wave

end ADM.Gowdy.VolumeCausal
