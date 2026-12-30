import ModularTime.Damped

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

theorem lower {P : ℝ → Prop}
    (h : ∀ᵐ x ∂line, ∀ᵐ y ∂line, P (x+y)) {a : ℝ} (p : 0 < a) :
    ∀ᵐ s : ℝ, a < s → P s := by
  have b : volume (Ioo 0 a) ≠ 0 := (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr p)).ne'
  obtain ⟨x,m,v⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae b
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h)
  rw [ae_restrict_iff' measurableSet_Ioi] at v
  rw [← eventually_add_left_iff volume x]
  filter_upwards [v] with y k z
  apply k
  exact show 0 < y by linarith [m.2]

theorem from_sum {P : ℝ → Prop} (h : ∀ᵐ x ∂line, ∀ᵐ y ∂line, P (x+y)) :
    ∀ᵐ s ∂line, P s := by
  have b (n : ℕ) := lower h (show 0 < 1/((n:ℝ)+1) by positivity)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr b] with s w p
  obtain ⟨n,m⟩ := exists_nat_one_div_lt (show 0 < s from p)
  exact w n m

def lift (f g : ℝ → ℂ) : Prop :=
  ∀ᵐ x ∂line, ∀ᵐ y ∂line, f x * f y = g (x+y) / Real.sqrt (x+y)

variable {f g : ℝ → ℂ} {A z : ℂ}

theorem collapse (v : lift f g)
    (p : ∀ᵐ x ∂line, f x = A * Complex.exp (z*x)) :
    ∀ᵐ s ∂line, g s = A * Real.sqrt s * f s := by
  have k : ∀ᵐ s ∂line, g s = A * Real.sqrt s * (A * Complex.exp (z*s)) := by
    apply from_sum
    filter_upwards [v,p,ae_restrict_mem measurableSet_Ioi] with x b m h
    filter_upwards [b,p,ae_restrict_mem measurableSet_Ioi] with y r n l
    have d : (Real.sqrt (x+y):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (add_pos h l)).ne'
    rw [m,n] at r
    rw [(div_eq_iff d).mp r.symm,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
  filter_upwards [p,k] with x m v
  rw [m]
  exact v

def dot (f g : ℝ → ℂ) := ∫ x, conj (f x) * g x ∂line

def weight (f : ℝ → ℂ) := ∫ x, Real.sqrt x * ‖f x‖^2 ∂line

theorem tilt (v : lift f g)
    (p : ∀ᵐ x ∂line, f x = A * Complex.exp (z*x)) :
    dot f g = A * weight f := by
  rw [dot,weight,← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [collapse v p] with x m
  rw [m,Complex.ofReal_mul]
  rw [show conj (f x) * (A*Real.sqrt x*f x) = A * (Real.sqrt x * (conj (f x)*f x)) by ring,
    Complex.conj_mul']
  simp

end ModularTime.RayModel
end
