import ClockFlow.Standing

/-! Orthogonality by a discrete Green identity. The same identity
computes the normalization of the state in the finite example. -/
noncomputable section
namespace ClockFlow.Gallery
open Real Finset FiniteSignal
variable {N j k l : ℕ}

def flux (x y v : ℝ) (j : ℕ) :=
  sin (j*x+v)*sin ((j+1:ℝ)*y) - sin ((j+1:ℝ)*x+v)*sin (j*y)

theorem change (x y v : ℝ) (j : ℕ) :
    2*(cos x-cos y) * (sin ((j+1:ℝ)*x+v)*sin ((j+1:ℝ)*y)) =
      flux x y v j - flux x y v (j+1) := by
  let u := (j+1:ℝ)*x+v
  let w := (j+1:ℝ)*y
  unfold flux
  rw [show (j:ℝ)*x+v = u-x by unfold u; ring,
    show (j:ℝ)*y = w-y by unfold w; ring,Nat.cast_succ,
    show (j+1+1:ℝ)*x+v = u+x by unfold u; ring,
    show (j+1+1:ℝ)*y = w+y by unfold w; ring]
  change 2*(cos x-cos y)*(sin u*sin w) =
    sin (u-x)*sin w - sin u*sin (w-y) - (sin u*sin (w+y)-sin (u+x)*sin w)
  rw [sin_sub u x,sin_sub w y,sin_add w y,sin_add u x]
  ring

theorem green {x v : ℝ} (h : sin ((N+2:ℝ)*x+v) = 0) (j : ℕ) :
    2*(cos x-cos (β N j)) *
      (∑ k ∈ range (N+1), sin ((k+1:ℝ)*x+v)*sin ((k+1:ℝ)*β N j)) =
      sin v*sin (β N j) := by
  rw [mul_sum]
  simp only [change,sum_range_sub']
  simp [flux,show (N+1+1:ℝ)=N+2 by ring,against,h]

def mode (N j k : ℕ) := sin ((j+1:ℝ)*β N k)

theorem different (p : j ≤ N) (q : k ≤ N) (d : j ≠ k) :
    ∑ l ∈ range (N+1), mode N j l * mode N k l = 0 := by
  have h := green (x := β N j) (v := 0) (N := N) (by rw [add_zero,against]) k
  rw [sin_zero,zero_mul,mul_eq_zero] at h
  have v : cos (β N j) ≠ cos (β N k) := by
    rcases lt_or_gt_of_ne d with u|u
    · exact (decreasing q u).ne'
    exact (decreasing p u).ne
  refine Eq.trans ?_ (h.resolve_left (mul_ne_zero two_ne_zero (sub_ne_zero.mpr v)))
  apply sum_congr rfl
  intro l _
  rw [mode,mode,symmetry N j l,symmetry N k l,add_zero]

theorem norm (p : j ≤ N) :
    ∑ k ∈ range (N+1), (mode N j k)^2 = (N+2:ℝ)/2 := by
  let x := β N j
  have e : 0 < sin x := sin_pos_of_pos_of_lt_pi (step_pos _ _) (less p)
  let w := fun k : ℕ => sin (((2:ℝ)*k+1)*x)
  have g (k : ℕ) :
      2*sin x * (mode N j k)^2 = sin x - (w (k+1)-w k)/2 := by
    let y := (k+1:ℝ)*x
    have a : w (k+1) = sin (2*y+x) := by unfold w y; push_cast; ring_nf
    have b : w k = sin (2*y-x) := by unfold w y; ring_nf
    rw [mode,symmetry N j k,a,b,sin_add (2*y) x,sin_sub (2*y) x,cos_two_mul' y]
    change 2*sin x*(sin y)^2 = _
    linear_combination sin x * sin_sq_add_cos_sq y
  have u : w (N+1) = -sin x := by
    have m : sin ((N+2:ℝ)*x) = 0 := against _ _
    unfold w
    rw [Nat.cast_succ,show (2*(N+1:ℝ)+1)*x = 2*((N+2:ℝ)*x)-x by ring,
      sin_sub,sin_two_mul,cos_two_mul',m]
    have l := sin_sq_add_cos_sq ((N+2:ℝ)*x)
    rw [m] at l
    linear_combination -sin x * l
  apply mul_left_cancel₀ (mul_pos two_pos e).ne'
  rw [mul_sum]
  simp only [g]
  rw [sum_sub_distrib,← sum_div,sum_range_sub w,u,
    show w 0 = sin x by simp [w],sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  ring

end ClockFlow.Gallery
