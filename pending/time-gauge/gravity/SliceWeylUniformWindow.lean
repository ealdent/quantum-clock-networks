import SliceWeylUniformWindowBeat

/-! # Uniform detection of finite energy windows for approximate tones -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Thermal
open MeasureTheory Filter Set
open WaveSharp (phase phase_norm phase_add phase_neg)
open Escape (tone energyMass mass_sum mass_nonneg)
open scoped Topology Real ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

variable {l r b E M : ℝ} {c : ℂ}

private theorem cost_partial (hl : l ≤ r) (v : Space)
    (h : ∀ t ∈ Icc l r, ‖flow t v - (c * tone E t) • v‖ ≤ b) (s : Finset Occ) :
    ∑ μ ∈ s, componentCost l r c E (total μ) * energyMass v μ ≤ (r-l) * b^2 := by
  let f (μ : Occ) (t : ℝ) := ‖tone (total μ) t - c * tone E t‖^2 * energyMass v μ
  have hc (μ : Occ) : Continuous (f μ) := by unfold f tone phase; fun_prop
  have hm (t : ℝ) (ht : t ∈ Icc l r) : ∑ μ ∈ s, f μ t ≤ b^2 := by
    let w := Escape.defect v (fun t => c * tone E t) t
    have he (μ : Occ) : f μ t = energyMass w μ := by
      unfold w f
      rw [energyMass,energyMass,Escape.entry,norm_mul,mul_pow]
      rfl
    simp only [he]
    have hw := mass_sum w
    exact (hw.summable.sum_le_tsum s (fun μ _ => mass_nonneg _ μ)).trans
      (le_trans hw.tsum_eq.le (pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2))
  have g := intervalIntegral.integral_mono_on (μ:=volume) hl
    ((continuous_finset_sum s (fun μ _ => hc μ)).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) hm
  rw [intervalIntegral.integral_finset_sum (f:=f) (fun μ _ => (hc μ).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul] at g
  simpa only [f,intervalIntegral.integral_mul_const,componentCost] using g

/-- The finite occupation set in the two-sided energy band about the target. -/
def band (E M : ℝ) : Finset Occ :=
  (Low.finite (E+M)).toFinset.filter (fun μ => |E-total μ| ≤ M)

def bandWeight (E M : ℝ) (v : Space) : ℝ := ∑ μ ∈ band E M, energyMass v μ

theorem bandWeight_le (E M : ℝ) (v : Space) : bandWeight E M v ≤ Low.weight (E+M) v := by
  unfold bandWeight band Low.weight
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun μ _ _ =>
    mass_nonneg v μ

/-- The mass of the complement times the integrated detuned error floor cannot exceed
the total error budget. No domain, charge or sign assumption on the energy is needed. -/
theorem window_estimate (hl : l ≤ r) (hM : 0 < M) (v : Space) (hv : ‖v‖ = 1)
    (h : ∀ t ∈ Icc l r, ‖flow t v - (c * tone E t) • v‖ ≤ b) :
    ((r-l)*(1 + ‖c‖^2) - 4*‖c‖/M) * (1 - bandWeight E M v) ≤ (r-l) * b^2 := by
  classical
  let s := band E M
  have hlow : HasSum (fun μ => if μ ∈ s then energyMass v μ else 0) (bandWeight E M v) := by
    have h' : bandWeight E M v = ∑ μ ∈ s, if μ ∈ s then energyMass v μ else 0 :=
      Finset.sum_congr rfl fun μ hm => (if_pos hm).symm
    rw [h']
    exact hasSum_sum_of_ne_finset_zero fun _ hμ => if_neg hμ
  have hm := ((mass_sum v).sub hlow).mul_left ((r-l)*(1 + ‖c‖^2) - 4*‖c‖/M)
  rw [hv,one_pow] at hm
  refine le_of_tendsto hm (Eventually.of_forall fun S => le_trans ?_ (cost_partial hl v h S))
  refine Finset.sum_le_sum fun μ _ => ?_
  by_cases hs : μ ∈ s
  · rw [if_pos hs,sub_self,mul_zero]
    exact mul_nonneg (component_nonneg hl _ _ _) (mass_nonneg _ _)
  rw [if_neg hs,sub_zero]
  by_cases hz : HasZero μ
  · rw [energyMass,show incl v μ = 0 from v.property μ hz]
    simp
  have hd : M < |E-total μ| := by
    refine lt_of_not_ge fun he => hs (Finset.mem_filter.mpr ⟨?_,he⟩)
    exact (Low.finite _).mem_toFinset.mpr ⟨hz,by linarith only [(abs_le.mp he).1]⟩
  have dne : E ≠ total μ := sub_ne_zero.mp (abs_pos.mp (hM.trans hd))
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
  exact le_trans (sub_le_sub_left
    (div_le_div_of_nonneg_left (by positivity) hM hd.le) _) (component_lower hl c dne)

/-- Uniform positive mass even in a two-sided window. -/
theorem band_mass (hl : l < r) (hb : 0 ≤ b) (hg : b^2 < 1 + ‖c‖^2) :
    ∃ M d : ℝ, 0 < M ∧ 0 < d ∧ ∀ (E : ℝ) (v : Space), ‖v‖ = 1 →
      (∀ t ∈ Icc l r, ‖flow t v - (c * tone E t) • v‖ ≤ b) →
      d ≤ bandWeight E M v := by
  let Z := (r-l) * (1 + ‖c‖^2 - b^2) / 2
  have hz : 0 < Z := div_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hg)) zero_lt_two
  let M := (4*‖c‖+1)/Z
  have hM : 0 < M := by unfold M; positivity
  let H := (r-l)*(1 + ‖c‖^2) - 4*‖c‖/M
  have hfloor : (r-l)*b^2 + Z ≤ H := by
    have hsmall : 4*‖c‖/M ≤ Z := by
      rw [div_le_iff₀ hM,show Z*M = 4*‖c‖+1 by unfold M; field_simp]
      linarith
    unfold H
    refine le_trans ?_ (sub_le_sub_left hsmall _)
    unfold Z
    exact le_of_eq (by ring)
  have hH : 0 < H := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl.le) (pow_nonneg hb 2)) hz) hfloor
  refine ⟨M,Z/H,hM,div_pos hz hH,?_⟩
  intro E v hv h
  rw [div_le_iff₀ hH]
  have he : H * (1 - bandWeight E M v) ≤ (r-l)*b^2 := window_estimate hl.le hM v hv h
  linarith only [hfloor,he]

theorem window_mass (hl : l < r) (hb : 0 ≤ b) (hg : b^2 < 1 + ‖c‖^2) :
    ∃ M d : ℝ, 0 < M ∧ 0 < d ∧ ∀ (E : ℝ) (v : Space), ‖v‖ = 1 →
      (∀ t ∈ Icc l r, ‖flow t v - (c * tone E t) • v‖ ≤ b) →
      d ≤ Low.weight (E+M) v := by
  obtain ⟨M,d,hM,hd,h⟩ := band_mass hl hb hg
  exact ⟨M,d,hM,hd,fun E v hv hv' => (h E v hv hv').trans (bandWeight_le E M v)⟩

#print axioms window_estimate
#print axioms band_mass
#print axioms window_mass
end ADM.Slice.Tidal.Fock.Thermal
