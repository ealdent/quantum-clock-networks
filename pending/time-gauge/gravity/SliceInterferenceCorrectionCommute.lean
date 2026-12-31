import SliceInterferenceCorrectionBranches
import SliceOrthogonalBands

/-! # Phase blindness for every operator commuting with one separating reading -/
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

theorem Bands.blind {hf : Continuous f} {hb : ∃ C : ℝ, ∀ r, |f r| ≤ C}
    (h : Bands f ξ ζ) : Blind (meter f hf hb) ξ ζ := by
  obtain ⟨a,b,hab,hξ,hζ⟩ := h
  intro A ha
  exact ⟨orthogonal_bands ha hab hξ hζ,orthogonal_bands_rev ha hab hξ hζ⟩

theorem blind_mono {hf : Continuous f} {hb : ∃ C : ℝ, ∀ r, |f r| ≤ C}
    (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ)
    (hm : StrictMonoOn f (Icc 0 (d/2+d))) :
    Blind (meter f hf hb) ξ (U d ξ) :=
  (bands_of_mono hd hξ hm).blind

theorem blind_view {hf : Continuous f} {hb : ∃ C : ℝ, ∀ r, |f r| ≤ C}
    (hd : 0 < d) (hT : d/2+d ≤ T/8) (hξ : Supported (Icc 0 (d/2)) ξ)
    (ht : |t| ≤ T/4) (hm : StrictMonoOn f (Icc (-(T/2)) (T/2))) :
    Blind (Shift.view t f hf hb) ξ (U d ξ) := by
  rw [Shift.view_eq]
  exact (bands_translated hd hT hξ ht hm).blind

variable (q : Launch u a j p T ε γ)

theorem shear_blind_at (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (ht : |t| ≤ T/4) :
    Blind (Family.shear q t) ξ (U d ξ) :=
  blind_view hd hT hξ ht (shear_mono q)

theorem shear_orthogonal_at (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (ht : |t| ≤ T/4) (hB : Commute B (Family.shear q t)) :
    ⟪ξ,B (U d ξ)⟫_ℂ = 0 ∧ ⟪U d ξ,B ξ⟫_ℂ = 0 :=
  shear_blind_at q hd hT hξ ht hB

theorem shear_blind (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) : Blind (Family.shear q 0) ξ (U d ξ) :=
  shear_blind_at q hd hT hξ (by rw [abs_zero]; exact div_nonneg q.duration.le (by norm_num))

theorem shear_orthogonal (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hB : Commute B (Family.shear q 0)) :
    ⟪ξ,B (U d ξ)⟫_ℂ = 0 ∧ ⟪U d ξ,B ξ⟫_ℂ = 0 :=
  shear_blind q hd hT hξ hB

theorem shear_mean (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hσ : σ^2 = 1) (hB : Commute B (Family.shear q 0)) :
    ⟪state d ξ σ,B (state d ξ σ)⟫_ℂ = (⟪ξ,B ξ⟫_ℂ + ⟪U d ξ,B (U d ξ)⟫_ℂ)/2 :=
  (shear_blind q hd hT hξ).mean hσ hB

theorem shear_equal (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hB : Commute B (Family.shear q 0)) :
    ⟪state d ξ 1,B (state d ξ 1)⟫_ℂ = ⟪state d ξ (-1),B (state d ξ (-1))⟫_ℂ :=
  (shear_mean q hd hT hξ (by norm_num : (1:ℝ)^2 = 1) hB).trans
    (shear_mean q hd hT hξ (by norm_num : (-1:ℝ)^2 = 1) hB).symm

theorem clock_orthogonal_at (b : Gauge u) (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (ht : |t| ≤ T/4) (hB : Commute B (Family.clock q b t)) :
    ⟪ξ,B (U d ξ)⟫_ℂ = 0 ∧ ⟪U d ξ,B ξ⟫_ℂ = 0 :=
  blind_view hd hT hξ ht (clock_mono q b) hB

/-- Commutation with the nine spatial metric entries at just one point suffices. -/
theorem site_orthogonal_at (b : Gauge u) (x : X) (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (ht : |t| ≤ T/4)
    (hB : ∀ i k : I, Commute B
      (Family.tensor b (Signal.segment q) q.duration t x (some i) (some k))) :
    ⟪ξ,B (U d ξ)⟫_ℂ = 0 ∧ ⟪U d ξ,B ξ⟫_ℂ = 0 := by
  apply clock_orthogonal_at q b hd hT hξ ht
  rw [Family.clock_eq q b (ht.trans (by linarith [q.duration])) x]
  exact Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun k _ =>
    (hB i k).smul_right _

#print axioms blind_view
#print axioms shear_orthogonal_at
#print axioms shear_orthogonal
#print axioms shear_mean
#print axioms shear_equal
#print axioms clock_orthogonal_at
#print axioms site_orthogonal_at

end ADM.Slice.Interference
