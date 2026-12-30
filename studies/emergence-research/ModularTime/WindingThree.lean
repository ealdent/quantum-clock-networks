import ModularTime.WindingPhase

noncomputable section
namespace ModularTime.Windings
open Real

def mix (F q x : ℝ) := (C ((F-4*q)*x) + 2*C (F*x) + C ((F+4*q)*x))/4

def defect (e : ℝ) := (1-C e)/2

theorem smallDefect (e : ℝ) : 0 ≤ defect e ∧ defect e ≤ π^2 * e^2 := by
  have h : defect e = sin (π*e)^2 := by
    unfold defect C
    rw [mul_assoc,Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (π*e)]
  rw [h, ← mul_pow]
  have n := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := π*e)) 2
  simp only [sq_abs] at n
  exact ⟨sq_nonneg _, n⟩

theorem window (F q x : ℝ) : mix F q x = C (F*x) * (1+C (4*q*x))/2 := by
  have h : C ((F+4*q)*x) = C (F*x)*C (4*q*x) - S (F*x)*S (4*q*x) := by
    rw [show (F+4*q)*x = F*x- -(4*q*x) by ring, csub, cneg, sneg]
    ring
  rw [mix,h,sub_mul,csub]
  ring

private lemma periodic (x : ℝ) (n : ℤ) : C (n+x) = C x := by
  rw [← wrap ((n:ℝ)+x) n, add_sub_cancel_left]

private lemma opposite (x : ℝ) : C (x-1/2) = -C x := by
  unfold C
  rw [mul_sub, show 2*π*(1/2) = π by ring, Real.cos_sub_pi]

structure Design (t F q v d e : ℝ) (i j n r : ℤ) : Prop where
  mid : F*(1/4) = i+1/4
  left : F*v = j+t
  spacing : 4*q*(1/4) = (n:ℝ)
  offset : 4*q*v = r-e
  opposite : 4*q*d = 1/2

theorem designRows {t F q v d e : ℝ} {i j n r : ℤ} (A : Design t F q v d e i j n r) :
    mix F q (1/4) = 0 ∧ mix F q v = C t*(1-defect e) ∧
    mix F q (v-1/4) = S t*(1-defect e) ∧ mix F q d = 0 ∧
    mix F q (d-1/4) = 0 ∧ mix F q (v-d) = C (F*(v-d))*defect e := by
  have z : C (1/2) = -1 := by unfold C; rw [show 2*π*(1/2) = π by ring,Real.cos_pi]
  have y : C (t-1/4) = S t := by rw [csub,c4,s4];ring
  have r1 : C (4*q*v) = C e := by
    rw [A.offset, sub_eq_add_neg, periodic, cneg]
  have r2 : C (F*(v-1/4)) = S t := by
    rw [mul_sub, A.left, A.mid,show (j:ℝ)+t-(i+1/4) = ((j-i:ℤ):ℝ)+(t-1/4) by
      push_cast; ring,periodic, y]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [window,A.mid,periodic,c4]; ring
  · rw [window,A.left,periodic,r1,defect];ring
  · rw [window,r2,mul_sub,A.spacing,wrap,r1,defect];ring
  · rw [window,A.opposite,z];ring
  · rw [window,mul_sub (4*q),A.spacing,wrap,A.opposite,z];ring
  · rw [window,mul_sub (4*q),A.opposite,opposite,r1,defect];ring

end ModularTime.Windings

