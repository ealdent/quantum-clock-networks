import GowdyBeamResolution

/-! # Isolating the accumulating metric defect by resolving frequencies -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum
open scoped Classical
open Defect (low high effective J)

variable {A a b : ℝ}

/-- No estimation of the low classical data is required. Only the spatial harmonics
    present in the detector are specified. The entire ultraviolet tail is allowed. -/
theorem shell_risk (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hA : 0 < A)
    (s : ℝ → Set ℕ) (hs : ∀ᶠ h in small, 0 ∉ s h ∧ idx h + 1 ∈ s h) :
    Tendsto (fun h => risk (bandLaw (strict zero_lt_one ha hb hab) (s h) A h) h
      ((b-a)*J A)) small (𝓝 0) := by
  refine select_risk _ hA (accumulated_control ha hb) s ((high_portion A ha hb).congr' ?_)
  filter_upwards [h_pos,hs] with h hh he
  rw [selected_ideal A hh ha hb,if_neg he.1,if_pos he.2,zero_add]

theorem highpass (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hA : 0 < A)
    (m : ℝ → ℕ) (hm : ∀ᶠ h in small, m h ≤ idx h) :
    Tendsto (fun h => risk (bandLaw (strict zero_lt_one ha hb hab) (Set.Ioi (m h)) A h) h
      (change (effective A) a b - change (low A).G a b)) small (𝓝 0) := by
  rw [excess A ha hb]
  exact shell_risk ha hb hab hA _ (hm.mono fun _ he =>
    ⟨Nat.not_lt_zero _,Nat.lt_succ_of_le he⟩)

theorem low_risk (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hA : 0 < A) :
    Tendsto (fun h => risk (bandLaw (strict zero_lt_one ha hb hab) {0} A h) h
      (change (low A).G a b)) small (𝓝 0) := by
  refine select_risk _ hA (accumulated_control ha hb) (fun _ => {0}) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h_pos] with h hh
  simp only [selected_ideal A hh ha hb,Set.mem_singleton_iff,if_true,Nat.succ_ne_zero,
    if_false,add_zero,low_change A ha hb]

theorem inactive_risk (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hA : 0 < A)
    (s : ℝ → Set ℕ) (hs : ∀ᶠ h in small, 0 ∉ s h ∧ idx h + 1 ∉ s h) :
    Tendsto (fun h => risk (bandLaw (strict zero_lt_one ha hb hab) (s h) A h) h 0)
      small (𝓝 0) := by
  refine select_risk _ hA (accumulated_control ha hb) s (tendsto_const_nhds.congr' ?_)
  filter_upwards [h_pos,hs] with h hh he
  rw [selected_ideal A hh ha hb,if_neg he.1,if_neg he.2,zero_add]

theorem outliers {μ : ℝ → Measure ℝ} {m ε : ℝ} (hε : 0 < ε)
    (hi : ∀ᶠ h in small, Integrable (fun z => (h*z-m)^2) (μ h))
    (he : Tendsto (fun h => risk (μ h) h m) small (𝓝 0)) :
    Tendsto (fun h => (μ h).real {z | ε ≤ |h*z-m|}) small (𝓝 0) := by
  have hz : Tendsto (fun h => risk (μ h) h m / ε^2) small (𝓝 0) := by
    simpa using he.div_const (ε^2)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hz
  filter_upwards [hi] with h hh
  have hm : 0 ≤ᵐ[μ h] fun z => (h*z-m)^2 := Eventually.of_forall fun _ => sq_nonneg _
  have he := mul_meas_ge_le_integral_of_nonneg hm hh (ε^2)
  rw [le_div_iff₀' (by positivity : 0 < ε^2),risk]
  have hh' : {z | ε ≤ |h*z-m|} = {z | ε^2 ≤ (h*z-m)^2} := by
    ext z
    simp only [Set.mem_setOf_eq]
    exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm.trans (by rw [sq_abs])
  rw [hh']
  exact he

theorem shell_outliers (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hA : 0 < A)
    (s : ℝ → Set ℕ) (hs : ∀ᶠ h in small, 0 ∉ s h ∧ idx h + 1 ∈ s h)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun h => (bandLaw (strict zero_lt_one ha hb hab) (s h) A h).real
      {z | ε ≤ |h*z - (b-a)*J A|}) small (𝓝 0) :=
  outliers hε (h_pos.mono fun _ hh => (band_moment _ _ _ hh _).1)
    (shell_risk ha hb hab hA s hs)

#print axioms shell_risk
#print axioms highpass
#print axioms low_risk
#print axioms inactive_risk
#print axioms shell_outliers

end ADM.Gowdy.Beam
