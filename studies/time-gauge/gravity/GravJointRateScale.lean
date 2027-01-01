import GravJoint

/-! # Unitary dilation of the scalar coordinate with arbitrary Chern amplitudes -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160


theorem exp_ae {p : ℝ → Prop} :
    (∀ᵐ t ∂μ, p t) ↔ ∀ᵐ x ∂volume, p (Real.exp x) := by
  classical
  simpa only [EventuallyEq,ite_eq_left_iff,one_ne_zero,imp_false,not_not]
    using HalfFock.Dilation.exp_ae_eq (fun t => if p t then 0 else 1) (fun _ => 0)

theorem scaled_ae (s : ℝ) {p : ℝ → Prop} (hp : ∀ᵐ t ∂μ, p t) :
    ∀ᵐ t ∂μ, p (Real.exp s * t) := by
  apply exp_ae.mpr
  have h := (measurePreserving_sub_right volume (-s)).quasiMeasurePreserving.ae (exp_ae.mp hp)
  simpa only [sub_neg_eq_add,Real.exp_add,mul_comm (Real.exp s)] using h

theorem norm_eq_of_norm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {v : Lp E 2 μ} {w : Lp F 2 μ} (h : ∀ᵐ t ∂μ, ‖v t‖ = ‖w t‖) : ‖v‖ = ‖w‖ :=
  le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.ge))

/-- A scalar envelope with the same norm and the same log-variance statistics. -/
def envelope (v : Space) : Weighted :=
  ((Lp.memLp v).norm.ofReal (K := ℂ)).toLp _

theorem envelope_ae (v : Space) : ⇑(envelope v) =ᵐ[μ] fun t => (‖v t‖:ℂ) :=
  ((Lp.memLp v).norm.ofReal (K := ℂ)).coeFn_toLp

theorem envelope_norm (v : Space) : ‖envelope v‖ = ‖v‖ := by
  apply norm_eq_of_norm
  filter_upwards [envelope_ae v] with t h
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

private def raw (s : ℝ) (v : Space) (t : ℝ) : Weighted :=
  (factor s t : ℂ) • v (Real.exp s * t)

private theorem raw_norm (s : ℝ) (v : Space) :
    ∀ᵐ t ∂μ, ‖evolution s (envelope v) t‖ = ‖raw s v t‖ := by
  filter_upwards [evolution_ae s (envelope v),scaled_ae s (envelope_ae v)] with t h e
  rw [h,e,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),raw,norm_smul,Complex.norm_real,Real.norm_eq_abs]

private theorem raw_mem (s : ℝ) (v : Space) : MemLp (raw s v) 2 μ := by
  refine (Lp.memLp (evolution s (envelope v))).congr_norm ?_ (raw_norm s v)
  have h : Continuous (fun t => (factor s t : ℂ)) := by unfold factor; fun_prop
  exact (h.stronglyMeasurable.smul ((Lp.stronglyMeasurable v).comp_measurable
    (show Measurable (fun t => Real.exp s * t) by fun_prop))).aestronglyMeasurable

private def applyScale (s : ℝ) (v : Space) : Space := (raw_mem s v).toLp _

private theorem applyScale_ae (s : ℝ) (v : Space) :
    ⇑(applyScale s v) =ᵐ[μ] raw s v := (raw_mem s v).coeFn_toLp

private theorem applyScale_norm (s : ℝ) (v : Space) : ‖applyScale s v‖ = ‖v‖ := by
  refine Eq.trans ?_ (((evolution s).norm_map (envelope v)).trans (envelope_norm v))
  apply norm_eq_of_norm
  filter_upwards [applyScale_ae s v,raw_norm s v] with t h e
  rw [h,e]

private theorem applyScale_zero (v : Space) : applyScale 0 v = v := by
  apply Lp.ext
  filter_upwards [applyScale_ae 0 v] with t h
  simp [h,raw,factor]

theorem factor_add (s r t : ℝ) :
    factor (s+r) t = factor s t * factor r (Real.exp s * t) := by
  unfold factor
  simp only [← Real.exp_add]
  congr 1
  rw [Real.exp_add s r]
  ring

private theorem applyScale_add (s r : ℝ) (v : Space) :
    applyScale s (applyScale r v) = applyScale (s+r) v := by
  apply Lp.ext
  filter_upwards [applyScale_ae s (applyScale r v),scaled_ae s (applyScale_ae r v),
    applyScale_ae (s+r) v] with t h e k
  rw [h,k,raw,e,raw,raw,smul_smul,Real.exp_add,factor_add,Complex.ofReal_mul,
    mul_assoc (Real.exp s),mul_left_comm (Real.exp s)]

def scale (s : ℝ) : Space ≃ₗᵢ[ℂ] Space where
  toFun := applyScale s
  invFun := applyScale (-s)
  left_inv v := by rw [applyScale_add,neg_add_cancel,applyScale_zero]
  right_inv v := by rw [applyScale_add,add_neg_cancel,applyScale_zero]
  norm_map' := applyScale_norm s
  map_add' v w := by
    apply Lp.ext
    filter_upwards [applyScale_ae s (v+w),scaled_ae s (Lp.coeFn_add v w),
      Lp.coeFn_add (applyScale s v) (applyScale s w),applyScale_ae s v,applyScale_ae s w]
      with t h e a b c
    rw [h,a,Pi.add_apply,b,c,raw,e,Pi.add_apply,smul_add]
    rfl
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [applyScale_ae s (z • v),scaled_ae s (Lp.coeFn_smul z v),
      Lp.coeFn_smul z (applyScale s v),applyScale_ae s v] with t h e a b
    rw [h,RingHom.id_apply,a,Pi.smul_apply,b,raw,e,Pi.smul_apply,smul_comm]
    rfl

theorem scale_ae (s : ℝ) (v : Space) :
    ⇑(scale s v) =ᵐ[μ] fun t => (factor s t : ℂ) • v (Real.exp s * t) :=
  applyScale_ae s v

theorem scale_zero (v : Space) : scale 0 v = v := applyScale_zero v

theorem scale_add (s r : ℝ) (v : Space) :
    scale s (scale r v) = scale (s+r) v := applyScale_add s r v

theorem scale_tensor (s : ℝ) (x y : Weighted) :
    scale s (tensor x y) = tensor (evolution s x) y := by
  apply Lp.ext
  filter_upwards [scale_ae s (tensor x y),scaled_ae s (tensor_ae x y),
    tensor_ae (evolution s x) y,evolution_ae s x] with t h e a b
  rw [h,e,a,b,smul_smul]

#print axioms scale
#print axioms scale_ae
#print axioms scale_zero
#print axioms scale_add
#print axioms scale_tensor
end ADM.Quantum.GravJoint.Rate
