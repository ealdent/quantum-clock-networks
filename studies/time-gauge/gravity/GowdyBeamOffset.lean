import GowdyBeamStress

/-! # Robustness to finite changes of the scalar subtraction or detector offset -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum
open Defect (J)
variable {A a b m ε h δ : ℝ}

def offsetBad (L ε δ : ℝ) := {x : ℝ × ℝ | misses L ε (x.1 + δ) x.2}

theorem offset_subset (L : ℝ) (he : 0 < ε)
    (hh : 0 < h) (hs : |h*δ| < ε*m/4) :
    offsetBad L ε δ ⊆ bad L (ε/2) ∪ Prod.snd ⁻¹' {v | m/2 ≤ |h*v-m|} := by
  rintro ⟨u,v⟩ hu
  change v ≤ 0 ∨ ε ≤ |(u+δ)/v-L| at hu
  change (v ≤ 0 ∨ ε/2 ≤ |u/v-L|) ∨ m/2 ≤ |h*v-m|
  by_contra! hx
  obtain ⟨⟨hv,hx⟩,hy⟩ := hx
  have hv' : m/2 < h*v := by linarith [(abs_lt.mp hy).1]
  have hd : |δ/v| < ε/2 := by
    rw [abs_div,abs_of_pos hv,div_lt_iff₀ hv]
    apply (mul_lt_mul_iff_right₀ hh).mp
    rw [abs_mul,abs_of_pos hh] at hs
    linarith [mul_lt_mul_of_pos_left hv' he]
  have hu' := hu.resolve_left hv.not_ge
  rw [add_div,add_sub_right_comm] at hu'
  exact hu'.not_gt ((abs_add_le _ _).trans_lt (by linarith))

theorem charge_outliers {B : Prescription} (H : Strict B) (hA : 0 < A) (he : 0 < ε) :
    Tendsto (fun h => (chargeLaw H 0 (initial A h)).real {v | ε ≤ |h*v-J A|})
      small (𝓝 0) := by
  have hr := low_signed H hA (fun _ => Fock.origin)
  simp only [at_launch] at hr
  refine outliers he ?_ hr
  filter_upwards [h_pos,mass_pos hA] with h hh hw
  have hh' := (signed_moment H hh hw (by norm_num : (1:ℝ)^2 = 1)
    (i:=0) (by rw [low_freq,low_data]) Fock.origin).1
  rwa [at_launch,one_mul] at hh'

theorem offset_stable (ha : 0 < a) (hb : 0 < b) (hab : a < b) (hA : 0 < A)
    (he : 0 < ε) {d : ℝ → ℝ} (hd : Tendsto (fun h => h*d h) small (𝓝 0)) :
    Tendsto (fun h => (experiment ha hb hab A h).real (offsetBad (b-a) ε (d h))) small (𝓝 0) := by
  have hm : 0 < J A := by unfold J; positivity
  have hc := charge_outliers (strict zero_lt_one ha hb hab) hA (half_pos hm)
  have he' := (elapsed ha hb hab hA (half_pos he)).add hc
  rw [add_zero] at he'
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ he'
  have hg : ∀ᶠ h in small, |h*d h| < ε*J A/4 := by
    exact hd.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε*J A/4 by rw [abs_zero]; positivity))
  filter_upwards [h_pos,hg] with h hh hs
  letI : IsProbabilityMeasure (experiment ha hb hab A h) := experiment_probability ha hb hab A h
  refine (measureReal_mono (offset_subset (b-a) he hh hs)).trans
    ((measureReal_union_le _ _).trans_eq ?_)
  let Y := {v | J A/2 ≤ |h*v-J A|}
  have hY : MeasurableSet Y := measurableSet_le measurable_const (by fun_prop)
  have hj := joint_charge (strict zero_lt_one ha hb hab) (strict zero_lt_one ha hb hab)
    (Set.Ioi 0) (initial A h)
  have hy : (experiment ha hb hab A h).real (Prod.snd ⁻¹' Y) =
      (chargeLaw (strict zero_lt_one ha hb hab) 0 (initial A h)).real Y := by
    rw [Measure.real,Measure.real,← hj,Measure.map_apply measurable_snd hY]
    rfl
  exact congrArg (fun u => (experiment ha hb hab A h).real (bad (b-a) (ε/2)) + u) hy

#print axioms offset_stable

end ADM.Gowdy.Beam
