import GowdyArealEnergyInverse
import GowdyArealEnergyDilation

/-! # Strong dependence of energy coordinates on positive mass

Each mass is obtained from mass one by dilation of the momentum
variable. The inverse channels use the reciprocal dilation.
-/
noncomputable section
namespace ADM.Gowdy.ArealEnergy
open History MeasureTheory Real Filter Set
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {m : ℝ}

theorem rad_scale (hm : 0 < m) (k : ℝ) : rad m k = √m * rad 1 k := by
  rw [rad, rad, ← sqrt_mul hm.le]
  congr 1
  ring

theorem weight_scale (hm : 0 < m) {k : ℝ} (hk : 0 < k) :
    weight m k = weight 1 k * √(√m) := by
  have hr := rad_pos zero_lt_one hk
  rw [weight, weight, ← sqrt_mul (by positivity), rad_scale hm]
  congr 1
  field_simp
  rw [sq_sqrt hm.le]

theorem energy_scale (hm : 0 < m) (p : ℝ) :
    energy m p = energy 1 ((√m)⁻¹ * p) := by
  rw [energy, energy, mul_pow, inv_pow, sq_sqrt hm.le]
  ring

theorem backWeight_scale (hm : 0 < m) (p : ℝ) :
    backWeight m p = √((√m)⁻¹) * backWeight 1 ((√m)⁻¹ * p) := by
  rw [backWeight, backWeight, ← sqrt_mul (by positivity), abs_mul,
    abs_of_pos (inv_pos.mpr (sqrt_pos.mpr hm))]
  congr 1
  field_simp
  rw [sq_sqrt hm.le]

theorem encode_dilate (σ : Bool) (hm : 0 < m) (x : Kin E) :
    encode σ m x = encode σ 1 (dilate (√m) x) := by
  apply Lp.ext
  filter_upwards [encode_ae σ hm x, encode_ae σ zero_lt_one (dilate (√m) x),
    rad_ae σ zero_lt_one (dilate_ae (sqrt_pos.mpr hm) x)] with k hk hu hd
  rw [hk, hu]
  by_cases h : 0 < k
  · rw [if_pos h, if_pos h, hd h, smul_smul, ← Complex.ofReal_mul,
      weight_scale hm h, rad_scale hm, mul_left_comm (sign σ)]
  rw [if_neg h, if_neg h]

theorem decode_dilate (σ : Bool) (hm : 0 < m) (y : Kin E) :
    decode σ m y = dilate (√m)⁻¹ (decode σ 1 y) := by
  have hi := inv_pos.mpr (sqrt_pos.mpr hm)
  apply Lp.ext
  filter_upwards [decode_ae σ hm y, dilate_ae hi (decode σ 1 y),
    scale_ae hi (decode_ae σ zero_lt_one y)] with p hp hu hd
  rw [hp, hu, hd]
  have he : (√m)⁻¹ * p ∈ side σ ↔ p ∈ side σ := by
    change 0 < sign σ * ((√m)⁻¹ * p) ↔ 0 < sign σ * p
    rw [mul_left_comm, mul_pos_iff_of_pos_left hi]
  by_cases h : p ∈ side σ
  · rw [indicator_of_mem h, indicator_of_mem (he.mpr h), smul_smul, ← Complex.ofReal_mul,
      backWeight_scale hm, energy_scale hm]
  rw [indicator_of_notMem h, indicator_of_notMem (mt he.mp h), smul_zero]

theorem encode_continuousAt (σ : Bool) (hm : 0 < m) (x : Kin E) :
    ContinuousAt (fun a => encode σ a x) m := by
  have h := (encode σ 1).continuous.continuousAt.comp
    ((dilate_continuousAt (sqrt_pos.mpr hm) x).comp continuous_sqrt.continuousAt)
  exact h.congr (eventually_gt_nhds hm |>.mono fun _ ha => (encode_dilate σ ha x).symm)

theorem decode_continuousAt (σ : Bool) (hm : 0 < m) (y : Kin E) :
    ContinuousAt (fun a => decode σ a y) m := by
  have hi := sqrt_pos.mpr hm
  have h := (dilate_continuousAt (inv_pos.mpr hi) (decode σ 1 y)).comp_of_eq
    (continuous_sqrt.continuousAt.inv₀ hi.ne') rfl
  exact h.congr (eventually_gt_nhds hm |>.mono fun _ ha => (decode_dilate σ ha y).symm)

theorem encode_continuous (σ : Bool) (x : Kin E) :
    ContinuousOn (fun m => encode σ m x) (Ioi 0) :=
  continuousOn_of_forall_continuousAt fun _ hm => encode_continuousAt σ hm x

theorem decode_continuous (σ : Bool) (y : Kin E) :
    ContinuousOn (fun m => decode σ m y) (Ioi 0) :=
  continuousOn_of_forall_continuousAt fun _ hm => decode_continuousAt σ hm y

private theorem joint (F : ℝ → Kin E →L[ℂ] Kin E)
    (hb : ∀ a x, ‖F a x‖ ≤ ‖x‖)
    (hc : ∀ a, 0 < a → ∀ x, ContinuousAt (fun b => F b x) a) :
    ContinuousOn (fun q : ℝ × Kin E => F q.1 q.2) {q | 0 < q.1} := by
  apply continuousOn_of_forall_continuousAt
  rintro ⟨a,x⟩ ha
  have h₁ : Tendsto (fun p : ℝ × Kin E => p.2) (𝓝 (a,x)) (𝓝 x) :=
    continuous_snd.tendsto _
  have h₂ : Tendsto (fun p : ℝ × Kin E => F p.1 x) (𝓝 (a,x)) (𝓝 (F a x)) :=
    (hc a ha x).tendsto.comp (continuous_fst.tendsto _)
  have h := (tendsto_iff_dist_tendsto_zero.mp h₁).add (tendsto_iff_dist_tendsto_zero.mp h₂)
  rw [add_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h
  refine (dist_triangle (F p.1 p.2) (F p.1 x) (F a x)).trans
    (add_le_add ?_ le_rfl)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hb _ _

theorem encode_joint (σ : Bool) :
    ContinuousOn (fun q : ℝ × Kin E => encode σ q.1 q.2) {q | 0 < q.1} :=
  joint (encode σ) (encode_bound σ) (fun _ => encode_continuousAt σ)

theorem decode_joint (σ : Bool) :
    ContinuousOn (fun q : ℝ × Kin E => decode σ q.1 q.2) {q | 0 < q.1} :=
  joint (decode σ) (decode_bound σ) (fun _ => decode_continuousAt σ)

#print axioms rad_scale
#print axioms weight_scale
#print axioms energy_scale
#print axioms backWeight_scale
#print axioms encode_dilate
#print axioms decode_dilate
#print axioms encode_continuousAt
#print axioms decode_continuousAt
#print axioms encode_continuous
#print axioms decode_continuous
#print axioms encode_joint
#print axioms decode_joint

end ADM.Gowdy.ArealEnergy
