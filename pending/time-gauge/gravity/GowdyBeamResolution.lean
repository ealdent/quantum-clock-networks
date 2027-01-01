import GowdyBeamBands

/-! # The subbands refine the physical spectral measure and retain both counterterms -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical
variable {B : Prescription} (H : Strict B) (S : Set ℕ) {a b : ℝ}

include H in
theorem complementary (z : Balanced) :
    value B S z + value B Sᶜ z = eigenvalue B z := by
  rw [← all_value H,value,value,value,← add_div]
  congr 1
  refine ((band_hasSum H S z.val).add (band_hasSum H Sᶜ z.val)).unique ?_
  exact (band_hasSum H Set.univ z.val).congr_fun (fun i => by
    by_cases hi : i ∈ S <;> simp [hi])

def resolved (H : Strict B) (S : Set ℕ) (U : Set ℝ) :=
  Coordinates.spectral H.eigenbasis (value B S) U

def bandLaw (H : Strict B) (S : Set ℕ) (A h : ℝ) :=
  Coordinates.law H.eigenbasis (value B S) (initial A h)

theorem resolved_probability (A h : ℝ) :
    IsProbabilityMeasure (bandLaw H S A h) :=
  Coordinates.probability H.eigenbasis (value B S) (initial_unit A h)

theorem resolved_born (A h : ℝ) {U : Set ℝ} (hU : MeasurableSet U) :
    bandLaw H S A h U = ENNReal.ofReal (‖resolved H S U (initial A h)‖^2) :=
  Coordinates.born _ _ _ hU

theorem commutes (T : Set ℕ) (U V : Set ℝ) (x : fixed) :
    resolved H S U (resolved H T V x) = resolved H T V (resolved H S U x) := by
  unfold resolved Coordinates.spectral
  rw [Coordinates.band_inter,Coordinates.band_inter,Set.inter_comm]

theorem full_projection (ha : 0 < a) (hb : 0 < b) (hab : a < b) (U : Set ℝ) :
    resolved (strict zero_lt_one ha hb hab) Set.univ U = projector zero_lt_one ha hb U := by
  have hh := strict zero_lt_one ha hb hab
  rw [resolved,projector,Spectrum.basis,dif_pos hab,Spectrum.reading,if_pos hab,funext (all_value hh)]

theorem full_law (ha : 0 < a) (hb : 0 < b) (hab : a < b) (A h : ℝ) :
    bandLaw (strict zero_lt_one ha hb hab) Set.univ A h = law ha hb A h := by
  have hh := strict zero_lt_one ha hb hab
  rw [bandLaw,law,measurement,Spectrum.basis,dif_pos hab,Spectrum.reading,if_pos hab,funext (all_value hh)]

theorem band_moment (A : ℝ) {h : ℝ} (hh : 0 < h) (m : ℝ) :
    Integrable (fun z => (h*z-m)^2) (bandLaw H S A h) ∧
    risk (bandLaw H S A h) h m =
      ‖(h:ℂ) • action (select B S) A h - (m:ℂ) • initial A h‖^2 :=
  scaled_moment ((selected_diagonal H S).centered (action_graph _ _ _)) hh m

theorem select_risk {A m : ℝ} (hA : 0 < A) (hb : Controlled B) (s : ℝ → Set ℕ)
    (hm : Tendsto (fun h => ideal (select B (s h)) A h) small (𝓝 m)) :
    Tendsto (fun h => risk (bandLaw H (s h) A h) h m) small (𝓝 0) := by
  have he : Tendsto (fun h : ℝ => (ideal (select B (s h)) A h : ℂ) • initial A h -
      (m:ℂ) • initial A h) small (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← sub_smul,norm_smul,initial_unit,mul_one,← Complex.ofReal_sub,Complex.norm_real]
    simpa using (hm.sub_const m).norm
  have hh := ((selected_residual hA hb s).add he).norm.pow 2
  simp only [sub_add_sub_cancel,add_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  exact hh.congr' (h_pos.mono fun h hp => (band_moment H (s h) A hp m).2.symm)

#print axioms complementary
#print axioms full_projection
#print axioms commutes
#print axioms select_risk

end ADM.Gowdy.Beam
