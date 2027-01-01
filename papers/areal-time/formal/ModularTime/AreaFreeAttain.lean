import ModularTime.AreaFreeParameter
import ModularTime.AreaWindowProfile

/-! The extremal path, with both its norm and velocity integrated
on the full unit interval. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory
set_option maxHeartbeats 1750000
variable {k t x : ℝ}

theorem cosh_mass (hk : 0 < k) : mass 1 (fun u => cosh (k*u)) = freeMass k := by
  let H (x : ℝ) := x/2+sinh (2*k*x)/(4*k)
  have hh : ∀ x, HasDerivAt H (cosh (k*x)^2) x := by
    intro x
    have h1 := (hasDerivAt_id' x).div_const 2
    have h2 := (((hasDerivAt_id' x).const_mul (2*k)).sinh).div_const (4*k)
    convert h1.fun_add h2 using 1
    rw [mul_assoc 2 k x,cosh_two_mul]
    field_simp
    linarith only [cosh_sq_sub_sinh_sq (k*x)]
  have hi := of_derivative (F:=H) (T:=1) (f:=fun u => cosh (k*u)^2) (by fun_prop) (fun x _ => hh x)
  rw [mass,hi.2 _ (right_mem_Icc.mpr zero_le_one)]
  simp only [H,mul_one,mul_zero,sinh_zero,zero_div,add_zero,sub_zero,sinh_two_mul,freeMass]
  field_simp
  ring

theorem velocity_mass (hk : 0 < k) :
    mass 1 (fun x => k*sinh (k*x)) = k^2*(freeMass k-1) := by
  have hc : IntegrableOn (fun x => cosh (k*x)^2) (Ioc (0:ℝ) 1) :=
    (show ContinuousOn _ (Icc (0:ℝ) 1) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← cosh_mass hk]
  unfold mass
  simp_rw [mul_pow,show ∀ u : ℝ, sinh u^2 = cosh u^2-1 by
    intro u; linarith only [cosh_sq_sub_sinh_sq u]]
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (0:ℝ) 1) := by
    exact continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_const_mul,integral_sub hc hi,setIntegral_const,Real.volume_real_Ioc,
    sub_zero,max_eq_left zero_le_one,one_smul]

theorem free_attain (hk : 0 < k) (h : balanceLaw k t) :
    ∃ F f : ℝ → ℝ, Primitive 1 F f ∧ IntegrableOn (fun x => f x^2) (Ioc 0 1) ∧
      mass 1 F = 1 ∧ mass 1 f = t^2 ∧ F 1^2 = height k ∧
      ∀ x ∈ Icc (0:ℝ) 1, F x^2 ≤ F 1^2 := by
  let m := √(freeMass k)
  have hp := zero_lt_one.trans_le (freeMass_ge hk)
  have he : m^2 = freeMass k := Real.sq_sqrt hp.le
  refine ⟨fun x => cosh (k*x)/m,fun x => k*sinh (k*x)/m,?_,?_,?_,?_,?_,?_⟩
  · apply of_derivative (by fun_prop)
    intro x _
    convert (((hasDerivAt_id' x).const_mul k).cosh.div_const m) using 1
    ring
  · apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    fun_prop
  · rw [mass_scale,cosh_mass hk,he,div_self hp.ne']
  · rw [mass_scale,velocity_mass hk,he,h,mul_div_cancel_right₀ _ hp.ne']
  · dsimp only
    rw [mul_one,div_pow,he,height]
  intro x hx
  dsimp only
  rw [mul_one,div_pow,div_pow]
  have hc : cosh (k*x) ≤ cosh k := by
    rw [cosh_le_cosh,abs_of_nonneg (mul_nonneg hk.le hx.1),abs_of_pos hk]
    exact mul_le_of_le_one_right hk.le hx.2
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (cosh_pos _).le hc 2) (sq_nonneg m)

theorem free_optimal (hk : 0 < k) (h : balanceLaw k t)
    {F f G g : ℝ → ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hf : Primitive x F f) (hg : Primitive (1-x) G g) (hw : F x = G (1-x))
    (hi : IntegrableOn (fun t => f t^2) (Ioc 0 x))
    (hj : IntegrableOn (fun t => g t^2) (Ioc 0 (1-x)))
    (hm : mass x F+mass (1-x) G ≤ 1) (hs : mass x f+mass (1-x) g ≤ t^2) :
    F x^2 ≤ height k := by
  rw [height_eq hk h,le_div_iff₀ (freeSlope_pos hk),mul_comm]
  exact (free_window hk.le hx hf hg hw hi hj).trans
    (add_le_add hs (mul_le_of_le_one_right (sq_nonneg k) hm))

end ModularTime.Gowdy.Window
