import ModularTime.AmbientForm

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Ambient
variable {p B s : ℝ} {x q u d : I → ℝ}

def bounded (x d : I → ℝ) (z B : ℝ) :=
  ∀ v : Space I, dot v (whole x d z v) ≤ B * dot v v

def raise (u d : I → ℝ) (z b : ℝ) : Space I :=
  (fun i => u i+z*b*d i,b)

variable {z b : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem remove (u d : I → ℝ) (z b : ℝ) : subtract d z (raise u d z b) = u := by
  funext i
  simp [subtract,raise]

omit [Fintype I] [DecidableEq I] in
theorem restore (d : I → ℝ) (z : ℝ) (v : Space I) :
    raise (subtract d z v) d z v.2 = v := by
  simp [subtract,raise]

omit [DecidableEq I] in
theorem energy_form (x d u : I → ℝ) (z b : ℝ) :
    dot (raise u d z b) (whole x d z (raise u d z b)) = ∑ i, x i*(u i)^2 := by
  rw [bilinear]
  simp only [remove,mul_assoc,← sq]

omit [DecidableEq I] in
theorem length_form (w : z^2 = p*(1+z^2)) (n : unit d) (u : I → ℝ) (b : ℝ) :
    dot (raise u d z b) (raise u d z b) =
      ((∑ i, u i^2)-p*(∑ i, d i*u i)^2) +
        ((1+z^2)*b+z*(∑ i, d i*u i))^2 / (1+z^2) := by
  have k (i) : (u i+z*b*d i)*(u i+z*b*d i) =
      u i^2 + 2*z*b*(d i*u i) + z^2*b^2*(d i^2) := by ring
  simp only [dot,raise,k,sum_add_distrib,← mul_sum,show ∑ i, d i^2=1 from n]
  field_simp
  linear_combination -(∑ i, d i*u i)^2 * w

omit [DecidableEq I] in
theorem equivalence (w : z^2 = p*(1+z^2)) (n : unit d) (k : 0 ≤ B) :
    bounded x d z B ↔ cap x d p B := by
  constructor
  · intro h v
    let b := -(z*(∑ i, d i*v i))/(1+z^2)
    have y : (1+z^2)*b+z*(∑ i, d i*v i) = 0 := by
      rw [show b = _ from rfl,mul_div_cancel₀ _ (by positivity : 1+z^2 ≠ 0)];ring
    have o := h (raise v d z b)
    simpa only [energy_form,length_form w n,y,zero_pow,OfNat.ofNat_ne_zero,
      ne_eq,not_false_eq_true,zero_div,add_zero] using o
  intro h v
  have f : ∀ y b, dot (raise y d z b) (whole x d z (raise y d z b)) ≤
      B * dot (raise y d z b) (raise y d z b) := by
    intro y b
    rw [energy_form,length_form w n]
    exact (h y).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) k)
  simpa only [restore] using f (subtract d z v) v.2

theorem slope (v : 0 < p) (k : p < 1) :
    (√p/√(1-p))^2 = p*(1+(√p/√(1-p))^2) := by
  have l := sub_pos.mpr k
  rw [div_pow,sq_sqrt v.le,sq_sqrt l.le]
  field_simp
  ring

end Ambient

end Bandwidth

end ModularTime.Krylov
end
