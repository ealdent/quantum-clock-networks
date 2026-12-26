import ClockFlow.SineModes
import ClockFlow.Companion

/-! Normalization of the optimal finite observer. -/
noncomputable section
namespace ClockFlow.Gallery
open Real Finset FiniteSignal
variable {N j k l : ℕ}

def leftMass (N j : ℕ) :=
  sin (β N j)^2 / (cos (tilt N)-cos (β N j))

def mass (N j : ℕ) :=
  sin (β N j)^2 / ((N+2:ℝ)*cos (tilt N)^2*sin (θ N j)^2)

theorem mass_pos (h : j ≤ N) : 0 < mass N j := by
  have a := tilt_cos N
  have b := theta_pos h
  have d := sin_pos_of_pos_of_lt_pi (step_pos N j) (less h)
  unfold mass
  positivity

theorem positive_side (h : j ≤ N) : 0 < cos (tilt N)-cos (β N j) :=
  sub_pos.mpr (abs_lt.mp (bounded h)).2

theorem separated (h : j ≤ N) : leftMass N j =
    2 * ∑ k ∈ range (N+1), cos (angles (tilt N) k) * (mode N k j * mode N 0 j) := by
  have p : sin ((N+2:ℝ)*tilt N+π/2) = 0 := by
    have f := phase_end N
    rw [angles,Nat.cast_succ,show (N+1+1:ℝ)=N+2 by ring] at f
    rw [f,add_halves,sin_pi]
  have e := green p j
  simp only [sin_add_pi_div_two,sin_pi_div_two,one_mul] at e
  rw [leftMass,div_eq_iff (positive_side h).ne']
  simp only [mode,Nat.cast_zero,zero_add,one_mul,← mul_assoc,← sum_mul,angles]
  linear_combination -sin (β N j) * e

theorem sum_left (N : ℕ) :
    ∑ j ∈ range (N+1), leftMass N j = (N+2:ℝ)*cos (tilt N) := by
  rw [sum_congr rfl (fun j h => separated (Nat.le_of_lt_succ (mem_range.mp h))),
    ← mul_sum,sum_comm]
  simp only [← mul_sum]
  rw [sum_range_succ']
  have e : ∑ k ∈ range N, cos (angles (tilt N) (k+1)) *
      ∑ j ∈ range (N+1), mode N (k+1) j * mode N 0 j = 0 := by
    apply sum_eq_zero
    intro i h
    rw [different (mem_range.mp h) (Nat.zero_le _) (by omega),mul_zero]
  rw [e,zero_add,show (∑ j ∈ range (N+1), mode N 0 j * mode N 0 j) = (N+2:ℝ)/2 by
    simpa only [pow_two] using norm (Nat.zero_le N)]
  rw [angles,Nat.cast_zero]
  ring_nf

theorem split (h : j ≤ N) :
    mass N j = (leftMass N j + leftMass N (N-j))/(2*(N+2:ℝ)*cos (tilt N)) := by
  have p := positive_side h
  have q := positive_side (Nat.sub_le N j)
  rw [flip h,cos_pi_sub,sub_neg_eq_add] at q
  have c := tilt_cos N
  have d := theta_pos h
  have u : cos (tilt N)^2*sin (θ N j)^2 = cos (tilt N)^2 - cos (β N j)^2 := by
    have t := sin_sq_add_cos_sq (θ N j)
    rw [theta_cos h] at t
    field_simp at t
    linarith
  rw [mass,leftMass,leftMass,flip h,sin_pi_sub,cos_pi_sub,mul_assoc _ (cos (tilt N)^2),u,
    sq_sub_sq,sub_neg_eq_add]
  field_simp
  ring

theorem total (N : ℕ) : ∑ j ∈ range (N+1), mass N j = 1 := by
  have c := tilt_cos N
  rw [sum_congr rfl (fun j h => split (Nat.le_of_lt_succ (mem_range.mp h))),
    ← sum_div,sum_add_distrib,show (∑ j ∈ range (N+1), leftMass N (N-j)) =
    ∑ j ∈ range (N+1), leftMass N j from sum_range_reflect _ _,sum_left]
  field_simp
  ring

end ClockFlow.Gallery
