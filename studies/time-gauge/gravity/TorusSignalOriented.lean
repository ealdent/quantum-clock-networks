import TorusSignalChoice

/-! # A fixed two-phase convention and a calibrated rate reserve -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window symbol energy)
variable {s c a : ℝ} {u : Atlas s c} (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ha : Window u a) (j : Site)

def reserve (s : ℝ) (j : Site) := amplitude b ρ s j / 24

theorem reserve_pos (s : ℝ) (j : Site) : 0 < reserve b ρ s j :=
  div_pos (amplitude_pos b ρ s j) (by norm_num)

def aligned (g : Fin 5) (j : Site) (t flip : Bool) : neutral :=
  if flip then -right g j t else right g j t

theorem aligned_unit (g : Fin 5) (j : Site) (t flip : Bool) : ‖aligned g j t flip‖ = 1 := by
  unfold aligned
  split <;> simp only [norm_neg,right_unit]

theorem aligned_orthogonal (g : Fin 5) (j : Site) (t flip : Bool) :
    ⟪left g j t,aligned g j t flip⟫_ℂ = 0 := by
  unfold aligned
  split <;> simp only [inner_neg_right,orthogonal,neg_zero]

def orientation (c : ℝ) : ℂ := if c < 0 then Complex.I else -Complex.I

theorem orientation_unit (c : ℝ) : ‖orientation c‖ = 1 := by
  unfold orientation
  split <;> simp

theorem orientation_slope (c : ℝ) (z : ℂ) {m : ℝ} (hm : 0 < m) :
    TorusAtlas.Clip.rate (dial b m) c * (orientation c * z).im =
      |(-4/c)| * z.re / m^2 := by
  rw [TorusAtlas.Clip.rate,dial_hbar b hm]
  unfold orientation
  split
  · rename_i h
    rw [abs_of_nonneg (div_nonneg_of_nonpos (by norm_num) h.le)]
    simp [Complex.mul_im,div_mul_eq_mul_div]
  · rename_i h
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) (not_lt.mp h))]
    simp [Complex.mul_im,div_mul_eq_mul_div]
    ring

theorem aligned_limit :
    ∃ (g : Fin 5) (t flip : Bool) (L : ℝ), reserve b ρ s j < L ∧
      Tendsto (fun m => (⟪left g j t,energy (dial b m) ρ ha s (aligned g j t flip)⟫_ℂ).re / m^3)
        (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨g,t,L,hL,h⟩ := choice b ρ ha j
  rcases le_total 0 L with hpos | hneg
  · rw [abs_of_nonneg hpos] at hL
    exact ⟨g,t,false,L,hL,h⟩
  rw [abs_of_nonpos hneg] at hL
  refine ⟨g,t,true,-L,hL,h.neg.congr (fun m => ?_)⟩
  simp only [realEntry,aligned,↓reduceIte,map_neg,inner_neg_right,Complex.neg_re,neg_div]

#print axioms aligned_limit
#print axioms orientation_slope
end ADM.Quantum.AntiWick.Infinite.Signal
