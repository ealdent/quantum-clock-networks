import GowdyVolumeVarianceBase

/-! # The range and symmetry of each site projection -/

noncomputable section
namespace ADM.Gowdy.VolumeVariance
open VolumeRotor VolumeGraph VolumeTrial
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

variable {N m : ℕ} [NeZero N] [NeZero m]
variable (δ η : ℝ) (i : ZMod N)

theorem Q_row (x : Space N m) (c : Config N m) :
    ∃ a : ℂ, ∀ u, Q N m δ η i x (Function.update c i u) = (profile δ η u : ℂ) * a := by
  refine ⟨∑ w : ZMod m × ZMod m, ((profile δ η w : ℂ) / normalizer m δ η) *
    x (Function.update c i w),fun u => ?_⟩
  rw [Q_apply,Function.update_self,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Function.update_idem,entry,Complex.ofReal_div,Complex.ofReal_mul]
  ring

theorem Q_fixed (x : Space N m) :
    Q N m δ η i x = x ↔ ∀ c : Config N m, ∃ a : ℂ, ∀ u,
      x (Function.update c i u) = (profile δ η u : ℂ) * a := by
  constructor
  · intro hx c
    obtain ⟨a,ha⟩ := Q_row δ η i x c
    rw [hx] at ha
    exact ⟨a,ha⟩
  intro h
  ext c
  obtain ⟨a,ha⟩ := h c
  have hc := ha (c i)
  rw [Function.update_eq_self] at hc
  rw [Q_apply]
  simp_rw [ha]
  exact (entry_profile δ η (c i) a).trans hc.symm

theorem Q_idem (x : Space N m) :
    Q N m δ η i (Q N m δ η i x) = Q N m δ η i x :=
  (Q_fixed δ η i _).mpr (Q_row δ η i x)

theorem Q_mul_self : Q N m δ η i * Q N m δ η i = Q N m δ η i := by
  apply ContinuousLinearMap.ext
  exact Q_idem δ η i

private def trade (m : ℕ) (i : ZMod N) :
    Equiv.Perm (Config N m × (ZMod m × ZMod m)) where
  toFun z := (Function.update z.1 i z.2,z.1 i)
  invFun z := (Function.update z.1 i z.2,z.1 i)
  left_inv z := by simp only [Function.update_idem,Function.update_eq_self,Function.update_self]
  right_inv z := by simp only [Function.update_idem,Function.update_eq_self,Function.update_self]

private theorem sum_trade (f : Config N m → ZMod m × ZMod m → ℂ) :
    (∑ c : Config N m, ∑ u : ZMod m × ZMod m, f (Function.update c i u) (c i)) =
      ∑ c : Config N m, ∑ u : ZMod m × ZMod m, f c u := by
  have he := Equiv.sum_comp (trade m i) (fun z => f z.1 z.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  exact he

theorem Q_inner (x y : Space N m) :
    ⟪Q N m δ η i x,y⟫_ℂ = ⟪x,Q N m δ η i y⟫_ℂ := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,Q_apply,map_sum,map_mul,entry_conj,
    Finset.mul_sum,Finset.sum_mul]
  have he := sum_trade i (fun c u =>
    entry δ η (c i) u * y (Function.update c i u) * conj (x c))
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Function.update_self,Function.update_idem,Function.update_eq_self]
  ring

theorem Q_sa : IsSelfAdjoint (Q N m δ η i) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  exact Q_inner δ η i

theorem Q_commute (j : ZMod N) :
    Commute (Q N m δ η i) (Q N m δ η j) := by
  by_cases h : i = j
  · rw [h]
  change Q N m δ η i * Q N m δ η j = Q N m δ η j * Q N m δ η i
  ext x c
  simp only [ContinuousLinearMap.mul_apply,Q_apply,Finset.mul_sum,
    Function.update_of_ne h,Function.update_of_ne (Ne.symm h)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Function.update_comm h,mul_left_comm]

#print axioms Q_row
#print axioms Q_fixed
#print axioms Q_idem
#print axioms Q_mul_self
#print axioms Q_inner
#print axioms Q_sa
#print axioms Q_commute

end ADM.Gowdy.VolumeVariance
