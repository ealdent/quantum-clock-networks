import SliceInterferenceBlind

/-! # A hard time gate and its two displaced images -/
noncomputable section
namespace ADM.Slice.Interference
open Filter Set MeasureTheory Shift Pair
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ξ ζ : H} {d r s t σ τ : ℝ}

private def mask (d : ℝ) : ℝ → ℂ := (Icc 0 (d/2)).indicator (fun _ => 1)

private theorem mask_measurable (d : ℝ) : Measurable (mask d) :=
  measurable_const.indicator measurableSet_Icc

private theorem mask_bound (d : ℝ) : ∀ᵐ η ∂(volume : Measure ℝ), ‖mask d η‖ ≤ 1 := by
  refine Eventually.of_forall fun η => ?_
  by_cases h : η ∈ Icc 0 (d/2) <;> simp [mask,h]

def gate (d : ℝ) : Op H := Quantum.Sharp.multiply (mask d) (mask_measurable d) (mask_bound d)

theorem gate_diagonal (d : ℝ) : Diagonal (gate d) :=
  measurable_diagonal _ _ _

theorem gate_ae (d : ℝ) (ψ : H) :
    ⇑(gate d ψ) =ᵐ[volume] fun η => if η ∈ Icc 0 (d/2) then ψ η else 0 := by
  filter_upwards [Quantum.Sharp.multiply_ae (mask d) (mask_measurable d) (mask_bound d) ψ]
    with η h
  rw [gate,h]
  by_cases hη : η ∈ Icc 0 (d/2) <;> simp [mask,hη]

theorem gate_self (d : ℝ) : IsSelfAdjoint (gate d) := by
  change ContinuousLinearMap.adjoint (gate d) = _
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gate_ae d ψ,gate_ae d φ] with η hψ hφ
  rw [hψ,hφ]
  split <;> simp

theorem gate_support (d : ℝ) (ψ : H) : Supported (Icc 0 (d/2)) (gate d ψ) := by
  filter_upwards [gate_ae d ψ] with η h hn
  rw [h,if_neg hn]

theorem gate_fix (hξ : Supported (Icc 0 (d/2)) ξ) : gate d ξ = ξ := by
  apply Lp.ext
  filter_upwards [gate_ae d ξ,hξ] with η h hη
  rw [h]
  split
  · rfl
  exact (hη ‹_›).symm

theorem gate_shift (hξ : Supported (Icc 0 (d/2)) ξ) (hr : d/2 < |r|) :
    gate d (U r ξ) = 0 := by
  apply Lp.ext
  filter_upwards [gate_ae d (U r ξ), U_supported hξ r,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
    with η h hs hz
  rw [h,hz]
  split
  · next hη =>
      apply hs
      rintro ⟨hl,hu⟩
      obtain ⟨hl',hu'⟩ := hη
      rcases lt_abs.mp hr with hp | hn <;> linarith
  rfl

#print axioms gate_diagonal
#print axioms gate_self
#print axioms gate_support
#print axioms gate_fix
#print axioms gate_shift

end ADM.Slice.Interference
