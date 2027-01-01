import GowdyVolumeSpanOrthogonal
import GowdyVolumeSpanModulate

/-! # Countable pointwise determination at arbitrary volume

Both launch and modulation are taken from the rationals. The packets
are fixed before the log area b and volume c are specified. The fixed
family detects the entire first component and the closure of the range
of the factor at each log area. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpan
open Filter History MeasureTheory Set VolumeProp VolumeTrace VolumeFlow VolumeCurrent VolumeChart
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open ArealFree (W)
variable {A : Model E} {d : ℕ → E} {y : E} {w : F}

theorem at_volume (G : Factor A F) (a b c : ℝ) (x z : Kin E)
    (h : ∀ r : ℚ, ⟪y,f A 1 a (W 0 (r : ℝ) x) b c⟫_ℂ +
      ⟪w,g G 1 a (W 0 (r : ℝ) z) b c⟫_ℂ = 0) :
    ⟪y,f A 1 a x b 0⟫_ℂ + ⟪w,g G 1 a z b 0⟫_ℂ = 0 := by
  have hp := pair_continuous G b x z y w
    (show Continuous (fun _ : ℝ => a) from continuous_const)
    (show Continuous (fun t : ℝ => c - t) from continuous_const.sub continuous_id)
  have hh := (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
    (p := fun t => ⟪y,f A 1 a x b (c-t)⟫_ℂ + ⟪w,g G 1 a z b (c-t)⟫_ℂ = 0) c
    (isClosed_eq hp continuous_const) (fun r => by
      simpa only [f_modulate,g_modulate] using h r)
  simpa only [sub_self] using hh

theorem orthogonal_all_iff (G : Factor A F) (b c : ℝ) (hd : DenseRange d) :
    (∀ (a r : ℚ) (i : Bool) (n : ℕ),
      ⟪y,f A 1 (a : ℝ) (W 0 (r : ℝ) (X i (d n))) b c⟫_ℂ +
      ⟪w,g G 1 (a : ℝ) (W 0 (r : ℝ) (Z i (d n))) b c⟫_ℂ = 0) ↔
      y = 0 ∧ ContinuousLinearMap.adjoint (G.B b) w = 0 := by
  constructor
  · intro h
    apply orthogonal G b hd
    intro a i n
    exact at_volume G (a : ℝ) b c _ _ (fun r => h a r i n)
  · rintro ⟨hy,hw⟩ a r i n
    rw [hy,inner_zero_left,zero_add,g,← ContinuousLinearMap.adjoint_inner_left,hw,inner_zero_left]

open TopologicalSpace (denseSeq denseRange_denseSeq)

theorem countable_iff [TopologicalSpace.SeparableSpace E] (G : Factor A F) (b c : ℝ) :
    (∀ (a r : ℚ) (i : Bool) (n : ℕ),
      ⟪y,f A 1 (a : ℝ) (W 0 (r : ℝ) (X i (denseSeq E n))) b c⟫_ℂ +
      ⟪w,g G 1 (a : ℝ) (W 0 (r : ℝ) (Z i (denseSeq E n))) b c⟫_ℂ = 0) ↔
      y = 0 ∧ ContinuousLinearMap.adjoint (G.B b) w = 0 :=
  orthogonal_all_iff G b c (denseRange_denseSeq E)

theorem zero_of_adjoint (B : E →L[ℂ] F) (h : w ∈ closure (Set.range B))
    (hk : ContinuousLinearMap.adjoint B w = 0) : w = 0 := by
  have hm : Set.range B ⊆ {v | ⟪w,v⟫_ℂ = 0} := by
    rintro _ ⟨u,rfl⟩
    change ⟪w,B u⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left,hk,inner_zero_left]
  have hc : IsClosed {v | ⟪w,v⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (closure_minimal hm hc h)

theorem total_on_range (G : Factor A F) (b c : ℝ) (hd : DenseRange d)
    (hw : w ∈ closure (Set.range (G.B b)))
    (h : ∀ (a r : ℚ) (i : Bool) (n : ℕ),
      ⟪y,f A 1 (a : ℝ) (W 0 (r : ℝ) (X i (d n))) b c⟫_ℂ +
      ⟪w,g G 1 (a : ℝ) (W 0 (r : ℝ) (Z i (d n))) b c⟫_ℂ = 0) :
    y = 0 ∧ w = 0 := by
  obtain ⟨hy,hk⟩ := (orthogonal_all_iff G b c hd).mp h
  exact ⟨hy,zero_of_adjoint (G.B b) hw hk⟩

#print axioms zero_of_adjoint
#print axioms total_on_range
#print axioms at_volume
#print axioms orthogonal_all_iff
#print axioms countable_iff

end ADM.Gowdy.VolumeSpan
