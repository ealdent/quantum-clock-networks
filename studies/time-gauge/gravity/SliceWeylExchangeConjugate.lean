import SliceWeylExchangeWeak

/-! # Conjugating powers weakly through a bounded exponential -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse.Exchange
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {A B : Module.End ℂ D}
  {z w d : ℂ} {T T' U : E →L[ℂ] E}


/-- Matrix-element form of A exp(wB) = exp(wB) (A + wd). -/
theorem conjugate (hA : Sym j A) (hc : A * B - B * A = d • (1 : Module.End ℂ D))
    (hu : Series j B w U) (x y : D) :
    ⟪j (A x),U (j y)⟫_ℂ = ⟪j x,U (j ((A + (w*d) • 1) y))⟫_ℂ := by
  have hs := (hasSum_nat_add_iff' 1).mpr
    ((hu.right (j (A x)) y).sub (hu.right (j x) (A y)))
  simp only [Finset.sum_range_one,pow_zero,Module.End.one_apply,hA x y,sub_self,sub_zero] at hs
  have he : ⟪j (A x),U (j y)⟫_ℂ - ⟪j x,U (j (A y))⟫_ℂ =
      (w*d) * ⟪j x,U (j y)⟫_ℂ := by
    refine hs.unique (((hu.right (j x) y).mul_left (w*d)).congr_fun fun n => ?_)
    rw [hA x _,move hc,map_add,map_smul,inner_add_right,inner_smul_right,
      mul_add,add_sub_cancel_left,← mul_assoc,step n]
    ring
  rw [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_add,map_smul,map_add,map_smul,inner_add_right,inner_smul_right]
  exact sub_eq_iff_eq_add'.mp he

theorem conjugate_pow (hA : Sym j A) (hc : A * B - B * A = d • (1 : Module.End ℂ D))
    (hu : Series j B w U) (n : ℕ) (x y : D) :
    ⟪j ((A^n) x),U (j y)⟫_ℂ =
      ⟪j x,U (j (((A + (w*d) • 1)^n) y))⟫_ℂ := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [pow_succ',Module.End.mul_apply,conjugate hA hc hu,ih]
    rw [pow_succ,Module.End.mul_apply]

#print axioms conjugate
#print axioms conjugate_pow
end ADM.Slice.Tidal.Fock.Pulse.Exchange
