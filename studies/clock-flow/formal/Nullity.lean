import ClockFlow.Challenge

/-! The entire disappearance of stationary modes is the rank of a
masked discrepancy. No inverse of the unknown compressed law is used. -/
noncomputable section
namespace ClockFlow.Tag.Test
open LinearMap Module
variable {R B C : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] {a : Test R B C} {K : B ≃ₗ[ℂ] B} {L : B →ₗ[ℂ] B}

theorem read_lift (h : a.Matched L) {w : C} (e : a.mismatch K L w = 0) :
    a.read (a.lift K w) = w := by
  have y : a.D (K (a.P w)) = a.compressed L w := sub_eq_zero.mp e
  change a.r⁻¹ • a.D (a.J (a.reference w) - K (a.P w)) = w
  rw [map_sub,h,y,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ a.nr,one_smul]

theorem lift_valid (h : a.Matched L) {w : C} (e : a.mismatch K L w = 0) :
    a.residual K (a.lift K w) = 0 := by
  rw [rows,read_lift h e]
  simp [lift,reference]
  constructor <;> abel

theorem lift_read {u : R × B} (e : a.residual K u = 0) :
    a.lift K (a.read u) = u := by
  have d := a.reconstruction K u
  simp [e,repair,adjust] at d
  rw [show ((0 : R),(0 : B)) = (0 : R × B) by rfl,add_zero] at d
  exact d.symm

def modes (h : a.Matched L) (K : B ≃ₗ[ℂ] B) :
    ker (a.residual K) ≃ₗ[ℂ] ker (a.mismatch K L) where
  toFun u := ⟨a.read u,mem_ker.mpr (by
    rw [a.identity K L h,mem_ker.mp u.property]
    simp [repair,adjust])⟩
  invFun w := ⟨a.lift K w,mem_ker.mpr (lift_valid h (mem_ker.mp w.property))⟩
  left_inv u := Subtype.ext (lift_read (mem_ker.mp u.property))
  right_inv w := Subtype.ext (read_lift h (mem_ker.mp w.property))
  map_add' _ _ := Subtype.ext (map_add a.read _ _)
  map_smul' _ _ := Subtype.ext (map_smul a.read _ _)

theorem all_slots (h : a.Matched L) :
    (∀ w, ∃ u, a.residual K u = 0 ∧ a.read u = w) ↔
      a.compressed K.toLinearMap = a.compressed L := by
  constructor
  · intro j
    ext w
    obtain ⟨u,e,rfl⟩ := j w
    apply sub_eq_zero.mp
    change a.mismatch K L (a.read u) = 0
    rw [a.identity K L h,e]
    simp [repair,adjust]
  intro j w
  have e : a.mismatch K L w = 0 := by rw [mismatch,j,sub_self,zero_apply]
  exact ⟨_,lift_valid h e,read_lift h e⟩

theorem full [FiniteDimensional ℂ C] (h : a.Matched L) :
    finrank ℂ (ker (a.residual K)) = finrank ℂ C ↔
      a.compressed K.toLinearMap = a.compressed L := by
  rw [(modes h K).finrank_eq]
  constructor
  · intro eq
    have p : ker (a.mismatch K L) = ⊤ := Submodule.eq_top_of_finrank_eq eq
    exact sub_eq_zero.mp (ker_eq_top.mp p)
  intro e
  rw [mismatch,e,sub_self,ker_zero,finrank_top]

end ClockFlow.Tag.Test
