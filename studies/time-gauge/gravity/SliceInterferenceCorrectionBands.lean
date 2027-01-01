import SliceInterference

/-! # Strict separation of the two arms by the actual launch clock -/
noncomputable section
namespace ADM.Slice.Interference
open Filter Set MeasureTheory Shift Pair
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ξ ζ : H} {d r s t σ τ : ℝ}

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
variable {s₀ c a T ε p : ℝ} {u : Atlas s₀ c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
variable {A B M : Op H} {f : ℝ → ℝ}

def Bands (f : ℝ → ℝ) (ξ ζ : H) : Prop :=
  ∃ a b : ℝ, a < b ∧ (∀ᵐ η ∂volume, ξ η ≠ 0 → f η ≤ a) ∧
    (∀ᵐ η ∂volume, ζ η ≠ 0 → b ≤ f η)

theorem bands_of_mono (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ)
    (hm : StrictMonoOn f (Icc 0 (d/2+d))) : Bands f ξ (U d ξ) := by
  have h₁ : d/2 ∈ Icc 0 (d/2+d) := ⟨by positivity,by linarith⟩
  have h₂ : d ∈ Icc 0 (d/2+d) := ⟨hd.le,by linarith⟩
  refine ⟨_,_,hm h₁ h₂ (half_lt_self hd),?_,?_⟩
  · filter_upwards [hξ] with η hη h
    have he : η ∈ Icc 0 (d/2) := Classical.byContradiction fun hn => h (hη hn)
    exact hm.monotoneOn ⟨he.1,he.2.trans h₁.2⟩ h₁ he.2
  filter_upwards [shifted hξ] with η hη h
  have he : η ∈ Icc d (d/2+d) := Classical.byContradiction fun hn => h (hη hn)
  exact hm.monotoneOn h₂ ⟨hd.le.trans he.1,he.2⟩ he.1

theorem bands_translated (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (ht : |t| ≤ T/4)
    (hm : StrictMonoOn f (Icc (-(T/2)) (T/2))) :
    Bands (fun η => f (η+t)) ξ (U d ξ) := by
  have he (η : ℝ) (hη : η ∈ Icc 0 (d/2+d)) : η+t ∈ Icc (-(T/2)) (T/2) := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    exact ⟨by linarith [hη.1],by linarith [hη.2]⟩
  apply bands_of_mono hd hξ
  exact fun x hx y hy hxy => hm (he x hx) (he y hy) (add_lt_add_right hxy t)

theorem shear_mono (q : Launch u a j p T ε γ) :
    StrictMonoOn (Signal.value u a T γ j ∘ Family.cut T) (Icc (-(T/2)) (T/2)) := by
  intro r hr t ht hrt
  have h := half_le_self q.duration.le
  have h₁ := abs_le.mpr hr
  have h₂ := abs_le.mpr ht
  rw [Function.comp_apply,Function.comp_apply,Family.cut_eq q.duration h₁,
    Family.cut_eq q.duration h₂]
  exact Signal.value_strict q (h₁.trans h) (h₂.trans h) hrt

theorem clock_mono (q : Launch u a j p T ε γ) (b : Gauge u) :
    StrictMonoOn (Family.clockSymbol u a T γ j) (Icc (-(T/2)) (T/2)) := by
  intro r hr t ht hrt
  exact sub_pos.mp ((mul_pos (Signal.rate_pos q) (sub_pos.mpr hrt)).trans_le
    (Family.clock_rate q b (abs_le.mpr hr) (abs_le.mpr ht) hrt.le))

/-- A quantitative spectral gap in the unshifted, normalized shear reading. -/
theorem shear_gap (q : Launch u a j p T ε γ) (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (ht : |t| ≤ T/4) :
    Quantum.Motion.Readout.speed u a j p * (d/2) ≤
      (Signal.value u a T γ j ∘ Family.cut T) (d+t) -
      (Signal.value u a T γ j ∘ Family.cut T) (d/2+t) := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have h₁ : |d+t| ≤ T/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |d/2+t| ≤ T/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h := half_le_self q.duration.le
  rw [Function.comp_apply,Function.comp_apply,Family.cut_eq q.duration h₁,
    Family.cut_eq q.duration h₂]
  have he := Signal.value_rate q (h₂.trans h) (h₁.trans h) (by linarith)
  rwa [show d+t-(d/2+t) = d/2 by ring] at he

#print axioms bands_of_mono
#print axioms bands_translated
#print axioms shear_mono
#print axioms clock_mono
#print axioms shear_gap

end ADM.Slice.Interference
