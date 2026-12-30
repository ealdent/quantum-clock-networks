import ModularTime.Chord

/-! Shift the acquisition times by the recurrence defects. Splitting a
small fraction of each excited population onto one extra energy cancels
the first derivative in every comparison at once. -/
namespace ModularTime.Split
open Real Finset Returns Unwrap
noncomputable section

def fraction (k h f : ℝ) := h*f/(1-k*h)
def level (q f k s : ℝ) := (1-q)*turn (f*s) + q*turn ((f+k)*s)

variable {k h B f q : ℝ}

theorem valid (r : 0 ≤ h) (a : k*h ≤ 1/2) (b : h*B ≤ 1/2) (l : 0 ≤ f) (u : f ≤ B) :
    0 ≤ fraction k h f ∧ fraction k h f ≤ 1 ∧ fraction k h f ≤ 2*h*B := by
  have d : 0 < 1-k*h := by linarith
  have o := mul_le_mul_of_nonneg_left u r
  unfold fraction
  refine ⟨div_nonneg (mul_nonneg r l) d.le,(div_le_iff₀ d).mpr (by linarith),
    (div_le_iff₀ d).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right a (mul_nonneg r (l.trans u))]

theorem inside (l : 0 ≤ q) (u : q ≤ 1) (f k s : ℝ) : ‖level q f k s‖ ≤ 1 := by
  unfold level
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg l,
    abs_of_nonneg (sub_nonneg.mpr u),turn,turn,modulus,modulus]
  linarith

theorem split (r : 0 ≤ h) (a : k*h ≤ 1/2) (p : 0 ≤ k) (b : h*B ≤ 1/2)
    (l : 0 ≤ f) (u : f ≤ B) {t d : ℝ} (m : ℤ) (e : k*t=m+d) :
    ‖level (fraction k h f) f k (t-h*d) - turn (f*t)‖ ≤ 2*π^2*B*h*d^2 := by
  let q := fraction k h f
  let s := t-h*d
  let y := (1-k*h)*d
  obtain ⟨g,o,_⟩ := valid r a b l u
  have den : 0 < 1-k*h := by linarith
  have w : q*(1-k*h) = h*f := div_mul_cancel₀ _ den.ne'
  have add (x z : ℝ) : turn (x+z) = turn x * turn z := by
    rw [turn,turn,turn,mul_add,phase_add]
  have v : turn ((f+k)*s) = turn (f*s) * turn y := by
    rw [← add]
    apply phase_iff.mpr
    refine ⟨m,?_⟩
    unfold s y
    linarith
  have z : turn (f*t) = turn (f*s) * turn (q*y) := by
    rw [← add,show f*s+q*y=f*t by unfold s y;rw [← mul_assoc q,w];ring]
  have e' : level q f k s - turn (f*t) = turn (f*s)*(1-q+q*turn y-turn (q*y)) := by
    rw [level,v,z];ring
  change ‖level q f k s - turn (f*t)‖ ≤ _
  rw [e',norm_mul,show ‖turn (f*s)‖ = 1 from modulus _,one_mul]
  apply (blend g o y).trans
  change 2*π^2*q*(1-q)*y^2 ≤ _
  rw [show 2*π^2*q*(1-q)*y^2 = 2*π^2*h*d^2*(f*((1-q)*(1-k*h))) by
    unfold y;linear_combination 2*π^2*(1-q)*(1-k*h)*d^2*w,
    show 2*π^2*B*h*d^2 = 2*π^2*h*d^2*B by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_of_le_one_right l ((mul_le_of_le_one_left den.le
    (sub_le_self 1 g)).trans (sub_le_self 1 (mul_nonneg p r)))).trans u

end
end ModularTime.Split
