import GowdyOrbitMeterBase

/-!
# The physical dial on one coherent product

A momentum direction at the selected site only shifts the angle of
integration. The radial response is unchanged. The other sites may
carry arbitrary finite displacements.
-/
noncomputable section
namespace ADM.Gowdy.OrbitMeter
open MeasureTheory Weyl Physical Operator Single
open Beam (circumference circumference_pos size)
open scoped InnerProductSpace Interval
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

private theorem size_rot (v : Label) (θ : ℝ) : size (Label.rot θ v) = size v := by
  rw [show size v = Label.distanceSq v origin by simp [size,Label.distanceSq,origin],
    ← Label.rot_distance θ v origin,rot_origin]
  simp [size,Label.distanceSq,origin]

private theorem symp_rot (v : Label) (θ δ R : ℝ) :
    Label.symp (Label.rot θ v) (Label.rot δ (axis R)) =
      Label.symp v (Label.rot (δ-θ) (axis R)) := by
  rw [← Label.rot_symp θ v,← Label.rot_add,show θ+(δ-θ) = δ by ring]

variable {w : Modes} {i : ℕ} {δ R : ℝ}

theorem sweep_error (hw : w.val i = Label.rot δ (axis R)) (z : Point)
    (a : Pair) (u θ : ℝ) :
    let x := evolution z.1 z.2 (gen w)
    ‖sweep i (kick u a) x θ -
      phase (u*R*signal i a z*Real.cos (-δ+θ)) • x‖ ≤ |u| * gain i a z := by
  intro x
  let v := Label.transfer (Fock.transfer z.1 z.2 i).adj (kick u a)
  have h := Beam.site_error w i (Label.rot θ v)
  rw [← (evolution z.1 z.2).norm_map,map_sub,map_smul,Physical.covariant,
    ← Label.rot_transfer,hw,symp_rot,size_rot] at h
  unfold v at h
  rw [Beam.transfer_adj _ (Fock.determinant z.1 z.2 i),kick_pair,kick_norm,
    show δ-θ = -(-δ+θ) by ring,Real.cos_neg] at h
  exact h

private def cosine (i : ℕ) (a : Pair) (u : ℝ) (x : Sector) (θ : ℝ) : Sector :=
  (↑(1/4 : ℝ) : ℂ) • (sweep i (kick u a) x θ + sweep i (kick (-u) a) x θ)

private theorem cosine_error (hw : w.val i = Label.rot δ (axis R)) (z : Point)
    (a : Pair) (u θ : ℝ) :
    let x := evolution z.1 z.2 (gen w)
    ‖cosine i a u x θ - micro (u*R*signal i a z) (-δ+θ) • x‖ ≤
      |u| * gain i a z / 2 := by
  intro x
  have hm := sweep_error hw z a (-u) θ
  simp only [neg_mul,abs_neg] at hm
  have hp := sweep_error hw z a u θ
  rw [cosine,← Complex.coe_smul,← phase_mean,mul_smul,add_smul,← smul_sub,
    add_sub_add_comm,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add hp hm))
    (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  exact le_of_eq (by ring)

private theorem integral_cosine (i : ℕ) (a : Pair) (u : ℝ) (x : Sector) :
    (∫ θ in (0:ℝ)..circumference, cosine i a u x θ) =
      (circumference:ℂ) • (ambient i a u).B x := by
  unfold cosine
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_add
    ((sweep_cont i _ x).intervalIntegrable _ _) ((sweep_cont i _ x).intervalIntegrable _ _)]
  simp only [ambient,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    twirl_apply,← smul_add]
  rw [smul_comm (circumference:ℂ),smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr circumference_pos.ne')]

private theorem integral_micro (b δ : ℝ) :
    (∫ θ in (0:ℝ)..circumference, micro b (-δ+θ)) = circumference * response b := by
  have hp : Function.Periodic (micro b) circumference :=
    fun θ => by rw [micro,micro,circumference,Real.cos_add_two_pi]
  rw [shifted_integral (micro_cont b) hp,response,mul_comm,div_mul_cancel₀ _ circumference_pos.ne']

theorem ambient_error (hw : w.val i = Label.rot δ (axis R)) (z : Point)
    (a : Pair) (u : ℝ) :
    let x := evolution z.1 z.2 (gen w)
    ‖(ambient i a u).B x - response (u*R*signal i a z) • x‖ ≤ |u| * gain i a z / 2 := by
  intro x
  let b := u*R*signal i a z
  have hf : Continuous (cosine i a u x) :=
    continuous_const.smul ((sweep_cont i _ x).add (sweep_cont i _ x))
  have hg : Continuous (fun θ => micro b (-δ+θ) • x) :=
    ((micro_cont b).comp (continuous_const.add continuous_id)).smul (continuous_const (y:=x))
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => cosine i a u x θ - micro b (-δ+θ) • x)
    (a := 0) (b := circumference) (C := |u| * gain i a z / 2)
    (fun θ _ => cosine_error hw z a u θ)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    integral_cosine,intervalIntegral.integral_smul_const,integral_micro,
    Complex.coe_smul,mul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg circumference_pos.le,
    sub_zero,abs_of_pos circumference_pos,mul_comm _ circumference] at he
  exact (mul_le_mul_iff_right₀ circumference_pos).mp he

theorem projected_error (hw : w.val i = Label.rot δ (axis R)) (z : Point)
    (a : Pair) (u : ℝ) :
    let x := evolve z.1 z.2 (P (gen w))
    ‖(dial i a u).B x - response (u*R*signal i a z) • x‖ ≤ |u| * gain i a z / 2 := by
  rw [evolve_project]
  exact (compress_error i a u _ _).trans (ambient_error hw z a u)

#print axioms sweep_error
#print axioms ambient_error
#print axioms projected_error

end ADM.Gowdy.OrbitMeter
