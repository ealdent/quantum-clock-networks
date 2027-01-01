import GowdySingleMeter

/-! # A one-site implementation without a global projection

Averaging a displacement over its sine/cosine plane commutes with every
mode rotation, as well as arbitrary unitaries on the other harmonics.
On the physical sector this implements exactly the compressed Weyl map.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Beam (circumference circumference_pos)
open scoped Classical

def sweep (i : ℕ) (z : Label) (x : Sector) (θ : ℝ) := Local i (Label.rot θ z) x

theorem sweep_eq (i : ℕ) (z : Label) (x : Sector) (θ : ℝ) :
    sweep i z x θ =
      shift (θ/freq i) (Local i z (shift (-(θ/freq i)) x)) := by
  have h := Physical.rotate_local (angles (θ/freq i)) i z (shift (-(θ/freq i)) x)
  change shift (θ/freq i) _ = Local i (Label.rot (freq i * (θ/freq i)) z)
    (shift (θ/freq i) (shift (-(θ/freq i)) x)) at h
  rw [←shift_add,add_neg_cancel,shift_zero,mul_div_cancel₀ _ (freq_pos i).ne'] at h
  exact h.symm

theorem sweep_cont (i : ℕ) (z : Label) (x : Sector) :
    Continuous (sweep i z x) := by
  have ht : Continuous (fun θ : ℝ => θ / freq i) := continuous_id.div_const _
  have hc := (Local i z).continuous.comp ((shift_continuous x).comp ht.neg)
  simpa only [Function.comp_def,←sweep_eq] using shift_joint.comp (ht.prodMk hc)

theorem sweep_period (i : ℕ) (z : Label) (x : Sector) :
    Function.Periodic (sweep i z x) circumference := by
  intro θ
  simp [sweep,Label.rot,circumference]

def averageKick (i : ℕ) (z : Label) : Sector →ₗ[ℂ] Sector where
  toFun x := (circumference⁻¹:ℂ) • (∫ θ in (0:ℝ)..circumference, sweep i z x θ)
  map_add' x y := by
    have h (θ : ℝ) : sweep i z (x+y) θ = sweep i z x θ + sweep i z y θ := map_add _ _ _
    simp only [h,intervalIntegral.integral_add ((sweep_cont i z x).intervalIntegrable _ _)
      ((sweep_cont i z y).intervalIntegrable _ _),smul_add]
  map_smul' c x := by
    have h (θ : ℝ) : sweep i z (c • x) θ = c • sweep i z x θ := map_smul _ _ _
    simp only [h,intervalIntegral.integral_smul,RingHom.id_apply]
    exact smul_comm ..

theorem average_bound (i : ℕ) (z : Label) (x : Sector) :
    ‖averageKick i z x‖ ≤ ‖x‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=circumference)
    (f:=sweep i z x) (C:=‖x‖) (fun θ _ => (Local i (Label.rot θ z)).norm_map x |>.le)
  rw [sub_zero,abs_of_pos circumference_pos] at h
  change ‖(circumference⁻¹:ℂ) • (∫ θ in (0:ℝ)..circumference, sweep i z x θ)‖ ≤ _
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg circumference_pos.le,
    inv_mul_le_iff₀ circumference_pos,mul_comm]
  exact h

def twirl (i : ℕ) (z : Label) : Sector →L[ℂ] Sector :=
  (averageKick i z).mkContinuous 1 (fun x => by rw [one_mul]; exact average_bound i z x)

theorem twirl_apply (i : ℕ) (z : Label) (x : Sector) :
    twirl i z x = (circumference⁻¹:ℂ) •
      (∫ θ in (0:ℝ)..circumference, sweep i z x θ) := rfl

theorem twirl_rotation (i : ℕ) (z : Label) (x : Sector) (α : ℕ → ℝ) :
    rotate α (twirl i z x) = twirl i z (rotate α x) := by
  rw [twirl_apply,twirl_apply,map_smul]
  congr 1
  let L := (rotate α).toContinuousLinearEquiv.toContinuousLinearMap
  change L (∫ θ in (0:ℝ)..circumference, sweep i z x θ) = _
  rw [←L.intervalIntegral_comp_comm ((sweep_cont i z x).intervalIntegrable _ _)]
  refine Eq.trans (intervalIntegral.integral_congr (fun θ _ => ?_)) (shifted_integral
    (sweep_cont i z (rotate α x)) (sweep_period i z (rotate α x)) (α i))
  change rotate α (Local i (Label.rot θ z) x) = _
  rw [Physical.rotate_local,←Label.rot_add]
  rfl

theorem twirl_other (i : ℕ) (z : Label) (x : Sector) {j : ℕ} (hji : j ≠ i) (W : Op H₂) :
    site Position₂.h j W (twirl i z x) = twirl i z (site Position₂.h j W x) := by
  rw [twirl_apply,twirl_apply,map_smul]
  congr 1
  let L := (site Position₂.h j W).toContinuousLinearEquiv.toContinuousLinearMap
  change L (∫ θ in (0:ℝ)..circumference, sweep i z x θ) = _
  rw [←L.intervalIntegral_comp_comm ((sweep_cont i z x).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr (fun θ _ =>
    site_commute Position₂.h hji W (W₂ (Label.rot θ z)) x)

theorem twirl_fixed (i : ℕ) (z : Label) (x : fixed) :
    twirl i z x.val = (P (Local i z x.val)).val := by
  have hm : twirl i z x.val ∈ fixed := by
    intro θ
    rw [shift,twirl_rotation]
    exact congrArg _ (x.property θ)
  let y : fixed := ⟨_,hm⟩
  have he : P (twirl i z x.val) = P (Local i z x.val) := by
    have ha (θ : ℝ) : P (sweep i z x.val θ) = P (Local i z x.val) := by
      rw [sweep_eq,project_shift,x.property]
    rw [twirl_apply,map_smul,←P.intervalIntegral_comp_comm
      ((sweep_cont i z x.val).intervalIntegrable _ _)]
    simp only [ha,intervalIntegral.integral_const,sub_zero,←Complex.coe_smul,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr circumference_pos.ne')]
  change P y.val = _ at he
  rw [P,Submodule.orthogonalProjection_mem_subspace_eq_self] at he
  exact congrArg Subtype.val he

#print axioms twirl_rotation
#print axioms twirl_other
#print axioms twirl_fixed

end ADM.Gowdy.Single
