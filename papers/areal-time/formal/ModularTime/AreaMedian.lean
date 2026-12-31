import ModularTime.AreaNicholson

/-! Three independent real outcomes with finite first absolute errors.
The median has a finite second error even when each second moment
separately diverges. No tail law is assumed. -/
noncomputable section
namespace ModularTime.Gowdy.Meter
open MeasureTheory
set_option maxHeartbeats 900000

def median (x y z : ℝ) := max (min x y) (max (min x z) (min y z))

theorem two_far (x y z t : ℝ) :
    let r := |median x y z - t|
    (r ≤ |x-t| ∧ r ≤ |y-t|) ∨ (r ≤ |x-t| ∧ r ≤ |z-t|) ∨ (r ≤ |y-t| ∧ r ≤ |z-t|) := by
  let m := median x y z
  rcases le_total m t with h|h
  · have ha (a : ℝ) (h' : a ≤ m) : |m-t| ≤ |a-t| := by
      rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (h'.trans h))]
      linarith
    have hh : (x ≤ m ∧ y ≤ m) ∨ (x ≤ m ∧ z ≤ m) ∨ (y ≤ m ∧ z ≤ m) := by
      have hl : max (min x y) (max (min x z) (min y z)) ≤ m := le_rfl
      simp only [max_le_iff,min_le_iff] at hl
      tauto
    exact hh.imp (And.imp (ha x) (ha y))
      (Or.imp (And.imp (ha x) (ha z)) (And.imp (ha y) (ha z)))
  · have ha (a : ℝ) (h' : m ≤ a) : |m-t| ≤ |a-t| := by
      rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (h.trans h'))]
      linarith
    have hl : m ≤ max (min x y) (max (min x z) (min y z)) := le_rfl
    simp only [le_max_iff,le_min_iff] at hl
    exact hl.imp (And.imp (ha x) (ha y))
      (Or.imp (And.imp (ha x) (ha z)) (And.imp (ha y) (ha z)))

theorem three (x y z t : ℝ) :
    (median x y z - t)^2 ≤ |x-t| * |y-t| + |x-t| * |z-t| + |y-t| * |z-t| := by
  rw [← sq_abs, sq]
  have a : 0 ≤ |x-t| * |y-t| := by positivity
  have b : 0 ≤ |x-t| * |z-t| := by positivity
  have c : 0 ≤ |y-t| * |z-t| := by positivity
  rcases two_far x y z t with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;>
    linarith only [mul_le_mul h k (abs_nonneg _) (abs_nonneg _),a,b,c]

theorem second_moment {μ ν τ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (t : ℝ) (hμ : Integrable (fun x => |x-t|) μ)
    (hν : Integrable (fun y => |y-t|) ν) (hτ : Integrable (fun z => |z-t|) τ) :
    let f (p : ℝ × ℝ × ℝ) := (median p.1 p.2.1 p.2.2 - t)^2
    Integrable f (μ.prod (ν.prod τ)) ∧
    (∫ p, f p ∂μ.prod (ν.prod τ)) ≤
      (∫ x, |x-t| ∂μ)*(∫ y, |y-t| ∂ν) + (∫ x, |x-t| ∂μ)*(∫ z, |z-t| ∂τ)
       + (∫ y, |y-t| ∂ν)*(∫ z, |z-t| ∂τ) := by
  intro f
  let g (x : ℝ) := |x-t|
  let one (x : ℝ) := (1:ℝ)
  have hi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable one ρ :=
    integrable_const _
  have ha := hμ.mul_prod (hν.mul_prod (hi τ))
  have hb := hμ.mul_prod ((hi ν).mul_prod hτ)
  have hc := (hi μ).mul_prod (hν.mul_prod hτ)
  let a (p : ℝ × ℝ × ℝ) := g p.1*(g p.2.1*one p.2.2)
  let b (p : ℝ × ℝ × ℝ) := g p.1*(one p.2.1*g p.2.2)
  let c (p : ℝ × ℝ × ℝ) := one p.1*(g p.2.1*g p.2.2)
  have hs : Integrable (fun p => a p + b p + c p) (μ.prod (ν.prod τ)) :=
    (ha.add hb).add hc
  have hl (p : ℝ × ℝ × ℝ) : f p ≤ a p + b p + c p := by
    simpa only [f,a,b,c,g,one,one_mul,mul_one] using three p.1 p.2.1 p.2.2 t
  have hf : Integrable f (μ.prod (ν.prod τ)) := by
    apply hs.mono' (Measurable.aestronglyMeasurable (by unfold f median; fun_prop))
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f p from sq_nonneg _)]
      exact hl p
  refine ⟨hf, (integral_mono hf hs hl).trans_eq ?_⟩
  rw [integral_add (f:=fun p => a p + b p) (g:=c) (ha.add hb) hc,
    integral_add (f:=a) (g:=b) ha hb]
  unfold a b c
  rw [integral_prod_mul g (fun p : ℝ × ℝ => g p.1 * one p.2),
    integral_prod_mul g (fun p : ℝ × ℝ => one p.1 * g p.2),
    integral_prod_mul one (fun p : ℝ × ℝ => g p.1 * g p.2),
    integral_prod_mul g one,integral_prod_mul one g,integral_prod_mul g g]
  simp [one,g]

end ModularTime.Gowdy.Meter
