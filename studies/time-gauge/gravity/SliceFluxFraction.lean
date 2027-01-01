import SliceFluxSlopeBound

/-! # Uniform estimates along every section of a moving segment -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
theorem along_unit {P : ℝ → ℝ → Prop}
    (h : ∀ t : ℝ → ℝ, (∀ s, t s ∈ Icc (0:ℝ) 1) → ∀ᶠ s in 𝓝 0, P s (t s)) :
    ∀ᶠ s in 𝓝 0, ∀ u ∈ Icc (0:ℝ) 1, P s u := by
  have e (s : ℝ) : ∃ a ∈ Icc (0:ℝ) 1, P s a → ∀ u ∈ Icc (0:ℝ) 1, P s u := by
    by_cases he : ∀ u ∈ Icc (0:ℝ) 1, P s u
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,fun _ => he⟩
    push Not at he
    obtain ⟨u,hu,hp⟩ := he
    exact ⟨u,hu,fun hq => (hp hq).elim⟩
  choose t ht hk using e
  filter_upwards [h t ht] with s hs
  exact hk s hs

variable {f g : ℝ → R} {a : R} {F G : ℝ → Data} {t : ℝ → ℝ}

theorem small_fraction (hf : Variation f 0) (hz : f 0 = 0)
    (ht : ∀ s, t s ∈ Icc (0:ℝ) 1) : Variation (fun s => t s • f s) 0 := by
  intro x
  have he (s : ℝ) (y : Point) :
      |eval y (secant (fun r => t r • f r) 0 s)| ≤ |eval y (secant f 0 s)| := by
    by_cases hs : s = 0
    · simp [hs]
    rw [secant,if_neg hs,secant,if_neg hs,hz,smul_zero,sub_zero,sub_zero,smul_comm,
      map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (ht s).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (ht s).2
  have hv := (hf x).tendsto
  rw [ContinuousAt]
  simp only [secant_zero,map_zero] at hv ⊢
  refine squeeze_zero_norm (fun y => ?_) (show Tendsto
    (fun y : Joint => |eval y.2 (secant f 0 y.1)|) (𝓝 (0,x)) (𝓝 0) by
      simpa only [abs_zero] using hv.abs)
  exact (Real.norm_eq_abs _).le.trans (he _ _)

theorem jet_fraction (hf : JetVariation f 0) (hz : f 0 = 0)
    (ht : ∀ s, t s ∈ Icc (0:ℝ) 1) : JetVariation (fun s => t s • f s) 0 := by
  intro is
  simp only [map_smul,map_zero]
  refine small_fraction (by simpa only [map_zero] using hf is) ?_ ht
  rw [hz,map_zero]

theorem Vanishes.fraction (hf : Vanishes F)
    (ht : ∀ s, t s ∈ Icc (0:ℝ) 1) : Vanishes (fun s => t s • F s) := by
  refine ⟨by rw [hf.at_zero,smul_zero],?_⟩
  intro i
  cases i with
  | E j k => exact jet_fraction (hf.rows (.E j k)) (by rw [hf.at_zero];rfl) ht
  | B j k => exact jet_fraction (hf.rows (.B j k)) (by rw [hf.at_zero];rfl) ht
#print axioms along_unit
#print axioms small_fraction
#print axioms jet_fraction
#print axioms Vanishes.fraction

end ADM.Slice.GraphFlux
