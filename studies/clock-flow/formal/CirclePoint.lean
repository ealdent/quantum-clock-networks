import ClockFlow.DefectRow

/-! A joint point is tested on just four vectors. This does not
require bounded point evaluation on an entire function space. -/
noncomputable section
namespace ClockFlow.Calibration
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e : E}

def Point (U X : E ≃ₗᵢ[ℂ] E) (e : E) (z w : ℂ) : Prop :=
  ∀ p q r t : ℂ, p • e + q • U e + r • X e + t • U (X e) = 0 →
    p + q*z + r*w + t*(z*w) = 0

theorem Test.relation (h : Test U X e) (pin : Point U X e 1 1) :
    ∃ c r : ℂ, ∀ z w, Point U X e z w →
      (z-r)*(1-c*w) = (1-r)*(1-c)*w := by
  obtain ⟨c,r,d,hid⟩ := h.identity
  rw [map_sub,map_smul,smul_sub,smul_smul] at hid
  have l : (-r) • e + (1:ℂ) • U e + (r*c-d) • X e + (-c) • U (X e) = 0 := by
    rw [one_smul,sub_smul,neg_smul,neg_smul]
    calc
      _ = U e - c • U (X e) - (r • e - (r*c) • X e + d • X e) := by abel
      _ = 0 := sub_eq_zero.mpr hid
  have i := pin _ _ _ _ l
  refine ⟨c,r,fun z w p => ?_⟩
  linear_combination p _ _ _ _ l - w*i

def phase (x : ℝ) : ℂ := (x-I)/(x+I)

theorem denom (x : ℝ) : (x:ℂ)+I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

theorem clear_phases {c r : ℂ} {x y : ℝ}
    (h : (phase x-r)*(1-c*phase y) = (1-r)*(1-c)*phase y) :
    I*(1-r)*x - I*(1-c)*y + (r+c) = 0 := by
  unfold phase at h
  have hx := denom x
  have hy := denom y
  field_simp at h
  linear_combination h / 2 + (r+c)*I_sq

end ClockFlow.Calibration
