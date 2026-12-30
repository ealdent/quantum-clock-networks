import ModularTime.VarianceOffset

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

open Extra

def signed (x q : I → ℝ) (b M r : ℝ) (i : I) := b*(q i * tilt M r (x i))

variable {x q : I → ℝ} {b M r s : ℝ}

omit [DecidableEq I] in
theorem early (n : ∑ i, q i = 1) (h : mean x q = M)
    (l : r*variance x q = M+s) :
    prefixMatch (energy x s) (signed x q b M r) b 2 := by
  intro j w
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · simp only [signed,pow_zero,mul_one,← mul_sum,tilt_form n h]
  simp only [signed,pow_one,mul_zero,mul_assoc,← mul_sum]
  rw [← mul_zero b]
  congr 1
  simpa only [mul_assoc] using tilt_first n h s r l

omit [DecidableEq I] in
theorem normalized (k : ∀ i, 0 < q i) (n : ∑ i, q i = 1) (h : mean x q = M)
    (l : r*variance x q = M+s) (t : b^2 * (1+r*(M+s)) = 1) :
    ∑ i, (signed x q b M r i)^2/q i = 1 := by
  rw [← t,← tilt_norm n h s r l,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold signed
  field_simp [(k i).ne']

omit [DecidableEq I] in
theorem escapes (k : ∀ i, 0 < q i) (a : ∀ i, 0 < energy x s i)
    (w : ∑ i, signed x q b M r i ^ 2 / q i = 1) :
    ¬ prefixMatch (energy x s) (signed x q b M r) b 3 := by
  intro p
  have e := p 1 (by decide)
  have f := p 2 (by decide)
  simp only [pow_one,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,mul_zero] at e f
  let u := signed x q b M r
  have d : ∑ i, (u i ^ 2 / q i) * energy x s i = 0 := by
    have t (i : I) :
        (u i ^ 2 / q i) * energy x s i =
        (b*(1+r*(M+s))) * (u i*energy x s i) - b*r*(u i*energy x s i^2) := by
      unfold u signed tilt energy
      field_simp [(k i).ne']
      ring
    simp only [t,sum_sub_distrib,← mul_sum,u,e,f,mul_zero,sub_zero]
  have g : ∀ i, 0 ≤ u i^2/q i := fun i => div_nonneg (sq_nonneg _) (k i).le
  have y : ∑ i, u i^2/q i = 0 := by
    apply sum_eq_zero
    intro i _
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (g j) (a j).le)).mp d i (mem_univ i))).resolve_right (a i).ne'
  exact zero_ne_one (y.symm.trans w)

end Bandwidth

end ModularTime.Krylov
end
