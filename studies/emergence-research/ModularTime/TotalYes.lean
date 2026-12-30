import ModularTime.SingleLine

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

/-- On C plus the half-line, a vector has vacuum component A and
function f. The square is a function of the sum alone precisely
when its two continuous variables agree with its one-leg value. -/
def square (A : ℂ) (f : ℝ → ℂ) :=
  ∀ᵐ x ∂line, ∀ᵐ y ∂line, f x * f y = A * f (x+y)

def tangent (A : ℂ) (f : ℝ → ℂ) (B : ℂ) (g : ℝ → ℂ) :=
  ∀ᵐ x ∂line, ∀ᵐ y ∂line,
    f x * g y + g x * f y = A * g (x+y) + B * f (x+y)

variable {f g : ℝ → ℂ} {A B : ℂ}

theorem shifted {P : ℝ → Prop} (e : ∀ᵐ x ∂line, P x) :
    ∀ᵐ x ∂line, ∀ᵐ y ∂line, P (x+y) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h
  filter_upwards [forward (le_of_lt h) e] with y k
  rw [add_comm]
  exact k

theorem coefficient {z C : ℂ} (h : square A f) (m : C ≠ 0)
    (e : ∀ᵐ x ∂line, f x = C * Complex.exp (z*x)) : C = A := by
  have d : ∀ᵐ x ∂line, ∀ᵐ y ∂line, C = A := by
    filter_upwards [h,e,shifted e] with x p q r
    filter_upwards [p,e,r] with y u v w
    rw [q,v,w,Complex.ofReal_add,mul_add,Complex.exp_add] at u
    apply mul_right_cancel₀ (mul_ne_zero m
      (mul_ne_zero (Complex.exp_ne_zero (z*x)) (Complex.exp_ne_zero (z*y))))
    rw [← u]
    ring
  obtain ⟨_,_,k⟩ := large 0 _ d
  obtain ⟨_,_,l⟩ := large 0 _ k
  exact l

theorem passing (h : square A f) (m : Measurable f) (l : LocallyIntegrable f volume)
    (w : ¬ ∀ᵐ x ∂line, f x = 0) :
    A ≠ 0 ∧ ∃ z : ℂ, ∀ᵐ x ∂line, f x = A * Complex.exp (z*x) := by
  obtain ⟨C,z,b,e⟩ := exponential m l ⟨fun s => A * f s,h⟩ w
  rw [← coefficient h b e]
  exact ⟨b,z,e⟩

theorem lone (n : A ≠ 0) (k : ∀ᵐ x ∂line, f x = 0)
    (h : tangent A f B g) : ∀ᵐ x ∂line, g x = 0 := by
  apply from_sum
  filter_upwards [k,shifted k,h] with x m u v
  filter_upwards [k,u,v] with y t l r
  simp [m,t,l,n] at r
  exact r

theorem passes (p : Coordinate) (A : ℂ) :
    square A (fun x => A * Complex.exp (pole p * x)) := by
  filter_upwards with x
  filter_upwards with y
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

end ModularTime.RayModel
end
