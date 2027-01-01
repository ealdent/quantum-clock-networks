import ModularTime.AreaEnvelope
import ModularTime.AreaRapidity
import ModularTime.AreaMeterBound

/-! A common linear upper bound in the price versus squared
separation plot produces a single decision rule. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Finset Real Cov
set_option maxHeartbeats 1000000

variable {I T : Type*} [Fintype I] {w : I → ℝ} {r b E : ℝ}

def observation (w u x : I → ℝ) := ∑ i, w i * excess (u i) (x i)
def omega (w u v : I → ℝ) := ∑ i, w i * rootGap (u i-v i)^2

theorem cost_nonneg (hw : ∀ i, 0 ≤ w i) (u x : I → ℝ) :
    0 ≤ observation w u x := sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

theorem cost_zero (w u : I → ℝ) : observation w u u = 0 := by
  simp [observation,excess,rootGap]

theorem cost_midpoint (w u v : I → ℝ) :
    let x := fun i => (u i + v i)/2
    observation w u x = omega w u v ∧ observation w v x = omega w u v := by
  intro x
  unfold observation omega x
  constructor
  · simp_rw [(middle_excess _ _).1]
  · simp_rw [(middle_excess _ _).2]

theorem root_triangle {x y z : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, 2*√(z i) ≤ √(x i) + √(y i)) :
    2*√(∑ i, z i) ≤ √(∑ i, x i) + √(∑ i, y i) := by
  have h1 (i : I) : 4*z i ≤ x i + y i + 2*(√(x i)*√(y i)) := by
    have ht := pow_le_pow_left₀ (by positivity) (h i) 2
    rw [mul_pow,Real.sq_sqrt (hz i),add_sq,Real.sq_sqrt (hx i),Real.sq_sqrt (hy i)] at ht
    linarith only [ht]
  have h2 := sum_le_sum (s:=univ) (fun i _ => h1 i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum] at h2
  have h3 := Real.le_sqrt_of_sq_le (Design.Charge.root_sum hx hy)
  have hp := sum_nonneg (s:=univ) (fun i _ => hx i)
  have hq := sum_nonneg (s:=univ) (fun i _ => hy i)
  rw [Real.sqrt_mul hp] at h3
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (sum_nonneg fun i _ => hz i),add_sq,Real.sq_sqrt hp,Real.sq_sqrt hq]
  linarith only [h2,h3]

theorem weighted_roots (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (p q z : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, 2*√(z i) ≤ √(p i) + √(q i)) :
    2*√(r + b*∑ i, w i*z i) ≤
      √(r+b*∑ i, w i*p i) + √(r+b*∑ i, w i*q i) := by
  let lift (f : I → ℝ) (o : Option I) := o.elim r (fun i => b*(w i*f i))
  have hn (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) : ∀ o, 0 ≤ lift f o := by
    rintro (_|i)
    · exact hr
    exact mul_nonneg hb (mul_nonneg (hw i) (hf i))
  have ht (o : Option I) : 2*√(lift z o) ≤ √(lift p o)+√(lift q o) := by
    cases o with
    | none => simp only [lift,Option.elim_none,two_mul,le_refl]
    | some i =>
      simp only [lift,Option.elim_some,Real.sqrt_mul hb,Real.sqrt_mul (hw i)]
      rw [mul_left_comm,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_left_comm,← mul_add]
      exact mul_le_mul_of_nonneg_left (h i) (by positivity)
  have hh := root_triangle (hn p hp) (hn q hq) (hn z hz) ht
  simpa only [Fintype.sum_option,lift,Option.elim_none,Option.elim_some,← mul_sum] using hh

theorem offset_triangle (hw : ∀ i, 0 ≤ w i) (u v x : I → ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    2*√(r + b*omega w u v) ≤
      √(r+b*observation w u x) + √(r+b*observation w v x) := by
  apply weighted_roots hw hb hr (fun i => excess (u i) (x i)) (fun i => excess (v i) (x i))
    (fun i => rootGap (u i-v i)^2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _)
  intro i
  rw [Real.sqrt_sq_eq_abs]
  exact pair_root _ _ _

/-- The same multiplier b at all labels suffices if this line
dominates the squared half gap at every two-label price. -/
theorem support (hw : ∀ i, 0 ≤ w i) (v : T → ℝ) (u : T → I → ℝ) (hb : 0 ≤ b)
    (hr : b*E ≤ r)
    (h : ∀ s t, ((v s-v t)/2)^2 ≤ r+b*(omega w (u s) (u t)-E)) :
    widthTest v (fun t => observation w (u t)) E r (fun _ => b) := by
  refine ⟨fun _ => ⟨hb,hr⟩,fun s t x => ?_⟩
  have ht := offset_triangle hw (u s) (u t) x hb (sub_nonneg.mpr hr)
  have he (p : ℝ) : r + b*(p-E) = r - b*E + b*p := by ring
  unfold radius
  rw [he,he]
  refine le_trans ?_ ht
  rw [← he]
  have hh : |v s - v t|/2 ≤ √(r+b*(omega w (u s) (u t)-E)) :=
    Real.le_sqrt_of_sq_le (by rw [div_pow,sq_abs,← div_pow]; exact h s t)
  linarith only [hh]

end ModularTime.Gowdy.Shared
