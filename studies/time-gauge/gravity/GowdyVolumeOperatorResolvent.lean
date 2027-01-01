import GowdyVolumeOperatorBase

/-! # Explicit resolvents on both half planes

The inverse multiplier acts on every Hilbert vector, is bounded by the
reciprocal distance to the real line, and returns a vector in the
operator domain. In particular both imaginary translates have full range.
-/
noncomputable section
namespace ADM.Gowdy.VolumeOperator
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeFlow VolumeTrace VolumeCurrent
open ArealFree (W)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {a : ℂ}

private theorem denominator (a : ℂ) (k : ℝ) : |a.im| ≤ ‖(k:ℂ) - a‖ := by
  simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using
    Complex.abs_im_le_norm ((k:ℂ) - a)

private theorem lower (ha : a.im ≠ 0) (k : ℝ) : (k:ℂ) - a ≠ 0 :=
  norm_pos_iff.mp ((abs_pos.mpr ha).trans_le (denominator a k))

private theorem inverse_bound (ha : a.im ≠ 0) (k : ℝ) :
    ‖((k:ℂ) - a)⁻¹‖ ≤ |a.im|⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.mpr ha) (denominator a k)

private theorem member (ha : a.im ≠ 0) (x : Kin E) :
    MemLp (fun k : ℝ => ((k:ℂ) - a)⁻¹ • x k) 2 (volume : Measure ℝ) := by
  have hm : Measurable (fun k : ℝ => ((k:ℂ) - a)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).measurable.inv
  refine (Lp.memLp x).of_le_mul (c := |a.im|⁻¹)
    (hm.aestronglyMeasurable.smul (Lp.memLp x).1) ?_
  exact Eventually.of_forall fun k => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (inverse_bound ha k) (norm_nonneg _)

private def divide (ha : a.im ≠ 0) (x : Kin E) : Kin E := (member ha x).toLp _

private theorem divide_ae (ha : a.im ≠ 0) (x : Kin E) :
    ⇑(divide ha x) =ᵐ[volume] fun k => ((k:ℂ) - a)⁻¹ • x k :=
  (member ha x).coeFn_toLp

private theorem divide_le (ha : a.im ≠ 0) (x : Kin E) :
    ‖divide ha x‖ ≤ |a.im|⁻¹ * ‖x‖ := by
  have he : ‖divide ha x‖ ≤ ‖((|a.im|⁻¹:ℝ):ℂ) • x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [divide_ae ha x,Lp.coeFn_smul ((|a.im|⁻¹:ℝ):ℂ) x] with k h h'
    rw [h,h',Pi.smul_apply,norm_smul,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ |a.im|⁻¹)]
    exact mul_le_mul_of_nonneg_right (inverse_bound ha k) (norm_nonneg _)
  rwa [norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ |a.im|⁻¹)] at he

/-- The bounded inverse of K − aI on all of momentum space. -/
def resolvent (ha : a.im ≠ 0) : Kin E →L[ℂ] Kin E :=
  LinearMap.mkContinuous
    { toFun := divide ha
      map_add' := fun x y => by
        apply Lp.ext
        filter_upwards [divide_ae ha (x+y),divide_ae ha x,divide_ae ha y,
          Lp.coeFn_add x y,Lp.coeFn_add (divide ha x) (divide ha y)] with k h h₁ h₂ hx hy
        rw [h,hy,Pi.add_apply,h₁,h₂,hx,Pi.add_apply,smul_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [divide_ae ha (c • x),divide_ae ha x,Lp.coeFn_smul c x,
          Lp.coeFn_smul c (divide ha x)] with k h h₁ hx hy
        rw [h,hy,Pi.smul_apply,h₁,hx,Pi.smul_apply,smul_comm] }
    |a.im|⁻¹ (divide_le ha)

theorem resolvent_ae (ha : a.im ≠ 0) (x : Kin E) :
    ⇑(resolvent ha x) =ᵐ[volume] fun k => ((k:ℂ) - a)⁻¹ • x k := divide_ae ha x

theorem resolvent_bound (ha : a.im ≠ 0) :
    ‖resolvent (E := E) ha‖ ≤ |a.im|⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (divide_le ha)

theorem resolvent_iff (ha : a.im ≠ 0) (x w : Kin E) :
    (x,w) ∈ (K E).graph ↔ resolvent ha (w - a • x) = x := by
  rw [graph_iff]
  constructor
  · intro hw
    apply Lp.ext
    filter_upwards [resolvent_ae ha (w - a • x),Lp.coeFn_sub w (a • x),
      Lp.coeFn_smul a x,hw] with k h hs hm hk
    rw [h,hs,Pi.sub_apply,hm,Pi.smul_apply,← hk,← sub_smul,inv_smul_smul₀ (lower ha k)]
  intro hx
  have hh := resolvent_ae ha (w - a • x)
  rw [hx] at hh
  filter_upwards [hh,Lp.coeFn_sub w (a • x),Lp.coeFn_smul a x] with k h hs hm
  have ht := congrArg (fun v : E => ((k:ℂ) - a) • v) h
  dsimp only at ht
  rw [smul_inv_smul₀ (lower ha k),hs,Pi.sub_apply,hm,Pi.smul_apply,sub_smul] at ht
  exact sub_left_injective ht

theorem onto (ha : a.im ≠ 0) (y : Kin E) :
    ∃ x w : Kin E, TimesK x w ∧ w - a • x = y := by
  let x := resolvent ha y
  have he : y + a • x - a • x = y := add_sub_cancel_right _ _
  exact ⟨x,y + a • x,graph_iff.mp ((resolvent_iff ha _ _).mpr (by rw [he])),he⟩

theorem onto_minus (y : Kin E) :
    ∃ x w : Kin E, TimesK x w ∧ w - Complex.I • x = y :=
  onto (a := Complex.I) (by simp) y

theorem onto_plus (y : Kin E) :
    ∃ x w : Kin E, TimesK x w ∧ w + Complex.I • x = y := by
  simpa only [neg_smul,sub_neg_eq_add] using onto (a := -Complex.I) (by simp) y

#print axioms resolvent
#print axioms resolvent_ae
#print axioms resolvent_bound
#print axioms resolvent_iff
#print axioms onto
#print axioms onto_minus
#print axioms onto_plus

end ADM.Gowdy.VolumeOperator
