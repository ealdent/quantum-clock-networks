import HalfUnitaryLapse

/-! # The mean-square topology on smooth lapse profiles

The original field type inherits the product topology of arbitrary
functions. We give the additive group of smooth lapses its own L² norm.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace Filter
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

theorem field_norm (f : R) : ‖embed (field f)‖^2 = variance f := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),embed_field]
  rfl

theorem variance_pos {f : R} (hf : f ≠ 0) : 0 < variance f := by
  simpa only [variance,pow_two] using Weight.lapse_square_pos hf

def Lapse := R
instance lapseGroup : AddCommGroup Lapse := inferInstanceAs (AddCommGroup R)
instance lapseModule : Module ℝ Lapse := inferInstanceAs (Module ℝ R)

def profile : Lapse ≃ₗ[ℝ] R where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def first : Lapse →ₗ[ℝ] Space where
  toFun f := embed (field (profile f))
  map_add' f g := by rw [map_add,field_add,map_add]
  map_smul' t f := by rw [map_smul,field_smul,map_smul,Complex.coe_smul]; rfl

theorem first_injective : Function.Injective first := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra h
  have hp := variance_pos (show profile f ≠ 0 from fun e => h (profile.map_eq_zero_iff.mp e))
  rw [← field_norm] at hp
  change 0 < ‖first f‖^2 at hp
  rw [hf,norm_zero] at hp
  norm_num at hp

instance lapseNorm : NormedAddCommGroup Lapse :=
  NormedAddCommGroup.induced _ _ first first_injective

instance lapseSpace : NormedSpace ℝ Lapse := NormedSpace.induced ℝ Lapse Space first

theorem lapse_norm (f : Lapse) : ‖f‖^2 = avg ((profile f)^2) := by
  rw [pow_two (profile f)]
  exact field_norm (profile f)

theorem lapse_variance (f : Lapse) : variance (profile f) = ‖f‖^2 :=
  (field_norm (profile f)).symm

variable {ι : Type*} {l : Filter ι} {F : ι → R} {f : R}

theorem strong_of_tests (A : ι → Unitary) (V : Unitary)
    (ht : ∀ p : P, Tendsto (fun t => A t (embed p)) l (𝓝 (V (embed p)))) (x : Space) :
    Tendsto (fun t => A t x) l (𝓝 (V x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := embed_dense.exists_dist_lt x (show 0 < ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (ht p) (ε/3) (by positivity)] with t ht'
  refine (dist_triangle4 _ (A t (embed p)) (V (embed p)) _).trans_lt ?_
  rw [(A t).isometry.dist_eq,V.isometry.dist_eq,dist_comm (embed p) x]
  linarith

theorem Orbit.distance (A : Orbit) (f g : R) (x : Space) :
    dist (A.unitary f x) (A.unitary g x) = ‖A.unitary (f-g) x - x‖ := by
  rw [← (A.unitary (-g)).isometry.dist_eq,A.add,A.add,neg_add_cancel,A.zero,
    add_comm (-g),← sub_eq_add_neg,dist_eq_norm]

theorem phase_bound (f : R) (p : P) :
    ‖U f (embed p) - embed p‖ ≤ ‖embed (field f * p)‖ := by
  have e := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x _ => (U_deriv f p x).hasDerivWithinAt)
    (C := ‖embed (field f*p)‖)
    (by intro x _; rw [norm_smul,norm_neg,Complex.norm_I,one_mul,LinearIsometryEquiv.norm_map])
  simpa only [zero_smul,one_smul,U_zero] using e

theorem field_tendsto (h : Tendsto (fun t => variance (F t)) l (𝓝 0)) (p : P) :
    Tendsto (fun t => ‖embed (field (F t) * p)‖) l (𝓝 0) := by
  have e := ((h.const_mul (Real.sqrt 3)).mul_const ‖embed (adj p*p)‖).sqrt
  rw [mul_zero,zero_mul,Real.sqrt_zero] at e
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun t => Real.le_sqrt_of_sq_le (field_bound p (F t))) e

theorem U_tendsto (h : Tendsto (fun t => variance (F t - f)) l (𝓝 0)) (x : Space) :
    Tendsto (fun t => U (F t) x) l (𝓝 (U f x)) := by
  refine strong_of_tests (fun t => U (F t)) (U f) ?_ x
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [U,Orbit.distance]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => phase_bound (F t-f) p)
    (field_tendsto h p)

theorem strong (x : Space) : Continuous (fun f : Lapse => U (profile f) x) := by
  refine continuous_iff_continuousAt.mpr fun f => U_tendsto (f:=profile f) (F:=profile) ?_ x
  simp_rw [← map_sub,lapse_variance]
  simpa using (((continuous_id.sub (continuous_const (y:=f))).norm.pow 2).tendsto f)

theorem strong_line (f : R) (x : Space) : Continuous (fun t : ℝ => U (t • f) x) := by
  simpa only [Function.comp_apply,map_smul,profile.apply_symm_apply] using
    (strong x).comp (continuous_id.smul (continuous_const (y:=profile.symm f)) :
      Continuous (fun t : ℝ => t • profile.symm f))

#print axioms lapse_norm
#print axioms phase_bound
#print axioms U_tendsto
#print axioms strong
#print axioms strong_line
end ADM.Quantum.HalfFock
