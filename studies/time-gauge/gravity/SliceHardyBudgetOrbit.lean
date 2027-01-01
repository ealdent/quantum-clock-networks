import SliceHardyBudgetScale

/-! # Exact energy and evolution scaling for each positive-frequency packet -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {T : ℝ}

private theorem shift_W (t : ℝ) (x : H) : Shift.U t x = W t 0 x := by
  apply Lp.ext
  filter_upwards [Shift.U_ae t x,W_ae t 0 x] with r hu hw
  rw [hu,hw,action,zero_mul,phase_zero,one_mul]

theorem resize_flow (hT : 0 < T) (x : Space) (t : ℝ) :
    flow t (resize hT x) = resize hT (flow (t/T) x) := by
  apply embed.injective
  rw [intertwine,resize_embed,resize_embed,intertwine,shift_W,shift_W,dilate_W,
    zero_div,mul_div_cancel₀ _ hT.ne']

theorem resize_deriv (hT : 0 < T) (x : ↥(GroupLaw.domain flow)) :
    HasDerivAt (fun r => flow r (resize hT x.val))
      ((1/T) • resize hT (GroupLaw.velocity flow x)) 0 := by
  have hx : HasDerivAt (fun r => flow r x.val) (GroupLaw.velocity flow x) 0 := domain_deriv x
  let hd := (resize hT).toContinuousLinearMap.restrictScalars ℝ
  have hi := hd.hasFDerivAt.comp_hasDerivAt 0 hx
  have he := hi.scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).div_const T) (zero_div T).symm
  simp_rw [resize_flow]
  exact he

def rescaled (hT : 0 < T) (x : ↥(GroupLaw.domain flow)) : ↥(GroupLaw.domain flow) :=
  ⟨resize hT x.val,_,resize_deriv hT x⟩

theorem rescaled_energy (hT : 0 < T) (x : ↥(GroupLaw.domain flow)) :
    energy flow (rescaled hT x) = (1/T) • resize hT (energy flow x) := by
  have hv : GroupLaw.velocity flow (rescaled hT x) =
      (1/T) • resize hT (GroupLaw.velocity flow x) :=
    (domain_deriv (rescaled hT x)).unique (resize_deriv hT x)
  rw [energy_eq,hv,energy_eq,map_smul,smul_comm]

theorem rescaled_mean (hT : 0 < T) (x : ↥(GroupLaw.domain flow)) :
    (⟪(rescaled hT x).val,energy flow (rescaled hT x)⟫_ℂ).re =
    (⟪x.val,energy flow x⟫_ℂ).re / T := by
  rw [rescaled_energy,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    show (rescaled hT x).val = resize hT x.val from rfl,(resize hT).inner_map_map,
    one_div,div_eq_inv_mul]

theorem rescaled_norm (hT : 0 < T) (x : ↥(GroupLaw.domain flow)) :
    ‖energy flow (rescaled hT x)‖ = ‖energy flow x‖ / T := by
  rw [rescaled_energy,norm_smul,LinearIsometry.norm_map,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hT),one_div,div_eq_inv_mul]

#print axioms resize_flow
#print axioms resize_deriv
#print axioms rescaled_energy
#print axioms rescaled_mean
#print axioms rescaled_norm

end ADM.Slice.Hardy
