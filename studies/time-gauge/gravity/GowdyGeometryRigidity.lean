import GowdyGeometryRiemann
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# A spatially varying periodic vacuum wave is genuinely curved

Two components of the full Riemann tensor suffice. Their simultaneous
vanishing on one slice forces φ to be constant there and t φₜ to be
identically zero or identically two. This test uses no mode expansion.
-/

noncomputable section
namespace ADM.Gowdy
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 740000

variable {φ γ : Field} {t : ℝ}

def VanishOnSlice (φ γ : Field) (t : ℝ) : Prop :=
  ∀ x : ℝ, Riem φ γ 2 3 2 3 (t,x) = 0 ∧ Riem φ γ 3 1 3 1 (t,x) = 0

def Exceptional (φ : Field) (t : ℝ) : Prop :=
  ∃ a b : ℝ, (b = 0 ∨ b = 2) ∧ ∀ x : ℝ, φ (t,x) = a ∧ t * dt φ (t,x) = b

private theorem orbit_eq (hφ : Regular φ) (hγ : Regular γ) (ht : 0 < t)
    (hz : VanishOnSlice φ γ t) (x : ℝ) :
    2 * dt φ (t,x) - t * dt φ (t,x) ^ 2 + t * dx φ (t,x) ^ 2 = 0 := by
  have h := (hz x).1
  rw [orbit_curvature hφ hγ (t,x) ht] at h
  have hZ : ratioZ φ γ (t,x) ≠ 0 := (div_pos (fiberZ_pos φ (t,x)) (base_pos φ γ (t,x))).ne'
  have e := (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))).resolve_left hZ
  dsimp only at e
  field_simp at e
  linear_combination e

/-- The second curvature component and the constraints turn the
spatial Hessian into a first-order equation with an integrating factor. -/
private theorem quotient_deriv (hφ : Regular φ) (hγ : Regular γ) (h : Reduced φ γ)
    (ht : 0 < t) (hz : VanishOnSlice φ γ t) (x : ℝ) :
    HasDerivAt (fun y => dx φ (t,y) / base φ γ (t,y)) 0 x := by
  obtain ⟨_,he,hf⟩ := h (t,x) ht
  have hj := orbit_eq hφ hγ ht hz x
  have hk := (hz x).2
  rw [longitudinal_curvature hφ hγ (t,x) ht] at hk
  have hi : dx (dx φ) (t,x) = 2 * Ax φ γ (t,x) * dx φ (t,x) := by
    simp only [At, Ax, Ct, Cx, he, hf, energy, flux] at hk ⊢
    linear_combination -2 * hk - dt φ (t,x) / 4 * hj
  have d := (hφ.xx (t,x) ht).div (base_x hφ (t,x) ht hγ) (base_pos φ γ (t,x)).ne'
  rw [hi, show 2 * Ax φ γ (t,x) * dx φ (t,x) * base φ γ (t,x) -
      dx φ (t,x) * (2 * Ax φ γ (t,x) * base φ γ (t,x)) = 0 by ring, zero_div] at d
  exact d

private theorem const_of_zero {f : ℝ → ℝ} (h : ∀ x : ℝ, HasDerivAt f 0 x) (x y : ℝ) :
    f x = f y := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := fun _ => (0 : ℝ))
    (a := y) (b := x) (fun u _ => h u) intervalIntegrable_const
  simpa [sub_eq_zero] using e.symm

theorem VanishOnSlice.gradient_zero (hz : VanishOnSlice φ γ t) (hφ : Regular φ)
    (hγ : Regular γ) (h : Reduced φ γ) (hf : Periodic φ) (ht : 0 < t) (x : ℝ) :
    dx φ (t,x) = 0 := by
  have hc : Continuous (fun y => φ (t,y)) :=
    continuous_iff_continuousAt.mpr fun y => (hφ.x (t,y) ht).continuousAt
  have hp : φ (t,0) = φ (t,2*Real.pi) := by simpa using (hf t ht 0).symm
  obtain ⟨z,_,he⟩ := exists_deriv_eq_zero (by positivity : 0 < 2*Real.pi) hc.continuousOn hp
  have eq := const_of_zero (quotient_deriv hφ hγ h ht hz) x z
  change dx φ (t,z) = 0 at he
  rw [he, zero_div] at eq
  exact (div_eq_zero_iff.mp eq).resolve_right (base_pos φ γ (t,x)).ne'

private theorem two_values {f : ℝ → ℝ} (hc : Continuous f) (hv : ∀ x, f x = 0 ∨ f x = 2)
    (x : ℝ) : f x = f 0 := by
  have hn (a b : ℝ) (ha : f a = 0) (hb : f b = 2) : False := by
    have hi : (1:ℝ) ∈ Icc (f a) (f b) := by rw [ha,hb]; norm_num
    obtain ⟨u,hu⟩ := intermediate_value_univ a b hc hi
    rcases hv u with h | h <;> linarith
  rcases hv x with hx | hx <;> rcases hv 0 with hy | hy
  · exact hx.trans hy.symm
  · exact (hn x 0 hx hy).elim
  · exact (hn 0 x hy hx).elim
  · exact hx.trans hy.symm

theorem VanishOnSlice.exceptional (hz : VanishOnSlice φ γ t)
    (hφ : Regular φ) (hγ : Regular γ) (h : Reduced φ γ) (hf : Periodic φ) (ht : 0 < t) :
    Exceptional φ t := by
  have dx0 := hz.gradient_zero hφ hγ h hf ht
  let v := fun x : ℝ => t * dt φ (t,x)
  have hv (x : ℝ) : v x = 0 ∨ v x = 2 := by
    have e := orbit_eq hφ hγ ht hz x
    rw [dx0 x] at e
    have hm : v x * (v x - 2) = 0 := by
      unfold v
      linear_combination -t * e
    exact (mul_eq_zero.mp hm).imp_right sub_eq_zero.mp
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_const.mul (hφ.xt (t,x) ht).continuousAt
  have hd (x : ℝ) : HasDerivAt (fun y => φ (t,y)) 0 x := by
    rw [← dx0 x]
    exact hφ.x (t,x) ht
  exact ⟨φ (t,0),v 0,hv 0,fun x => ⟨const_of_zero hd x 0, two_values hc hv x⟩⟩

#print axioms VanishOnSlice.gradient_zero
#print axioms VanishOnSlice.exceptional

end ADM.Gowdy
