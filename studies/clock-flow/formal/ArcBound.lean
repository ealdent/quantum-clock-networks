import ClockFlow.FrameLeak
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! A scalar speed limit inclusive of both poles. Regularizing by
q<1 before the mean value theorem avoids division by zero. -/
noncomputable section
namespace ClockFlow.Transport
open Real Set Filter Topology
variable {x q d m a b : ℝ}

theorem angle_deriv (p : |x| < 1) :
    HasDerivAt arccos (-√(1-x^2))⁻¹ x := by
  have r := abs_lt.mp p
  have z : 0 < 1-x^2 := by nlinarith [r.1,r.2]
  have t := hasDerivAt_cos (arccos x)
  rw [sin_arccos] at t
  exact HasDerivAt.of_local_left_inverse continuous_arccos.continuousAt t
    (neg_ne_zero.mpr (sqrt_pos.mpr z).ne') (Filter.mem_of_superset (Ioo_mem_nhds r.1 r.2) (
      fun _ h => cos_arccos h.1.le h.2.le))

theorem slowed (p : 0 < q) (e : q < 1) (positive : 0 ≤ m)
    (r : |x| ≤ 1) (h : d^2 ≤ m^2*(1-x^2)) :
    |(-√(1-(q*x)^2))⁻¹ * (q*d)| ≤ m := by
  have w : |q*x| < 1 := by rw [abs_mul,abs_of_pos p]; nlinarith
  have s : 0 < 1-(q*x)^2 := by obtain ⟨l,u⟩ := abs_lt.mp w; nlinarith
  apply (sq_le_sq₀ (abs_nonneg _) positive).mp
  rw [sq_abs,mul_pow,inv_pow,neg_sq,sq_sqrt s.le,inv_mul_le_iff₀ s,mul_pow,mul_pow]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg q),
    mul_nonneg (sq_nonneg m) (show 0 ≤ 1-q^2 by nlinarith)]

theorem angular_limit {f g : ℝ → ℝ} (p : 0 ≤ m) (ab : a < b)
    (cont : ContinuousOn f (Icc a b))
    (range : ∀ x ∈ Icc a b, |f x| ≤ 1)
    (der : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (bound : ∀ x ∈ Ioo a b, (g x)^2 ≤ m^2*(1-(f x)^2)) :
    |arccos (f b)-arccos (f a)| ≤ m*(b-a) := by
  let h := fun q : ℝ => |arccos (q*f b)-arccos (q*f a)|
  have near : ∀ q ∈ Ioo (0:ℝ) 1, h q ≤ m*(b-a) := by
    intro q hq
    let G := fun x => arccos (q*f x)
    let D := fun x => (-√(1-(q*f x)^2))⁻¹ * (q*g x)
    have k : ContinuousOn G (Icc a b) := continuous_arccos.comp_continuousOn
      (continuousOn_const.mul cont)
    have l (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt G (D x) x := by
      have r : |q*f x| < 1 := by
        rw [abs_mul,abs_of_pos hq.1]
        exact (mul_le_of_le_one_right hq.1.le (range _ (Ioo_subset_Icc_self hx))).trans_lt hq.2
      exact (angle_deriv r).comp (h := fun x => q*f x) x ((der x hx).const_mul q)
    obtain ⟨x,hx,w⟩ := exists_hasDerivAt_eq_slope G D ab k l
    have v : |D x| ≤ m :=
      slowed hq.1 hq.2 p (range _ (Ioo_subset_Icc_self hx)) (bound x hx)
    rw [w,abs_div,abs_of_pos (sub_pos.mpr ab),div_le_iff₀ (sub_pos.mpr ab)] at v
    exact v
  have closed : IsClosed {q | h q ≤ m*(b-a)} := isClosed_le (by unfold h; fun_prop) continuous_const
  have e : closure (Ioo (0:ℝ) 1) ⊆ {q | h q ≤ m*(b-a)} := closure_minimal near closed
  rw [closure_Ioo zero_ne_one] at e
  simpa [h] using (show h 1 ≤ m*(b-a) from e ⟨zero_le_one,le_rfl⟩)

end ClockFlow.Transport
