import ClockFlow.SpinFilter

/-! Every finite return test is saturated by a finite direct sum of
spin planes. This proof includes the N=0 endpoint. -/
noncomputable section
namespace ClockFlow.Spin
open Real Arrow FiniteSignal Gallery Finset
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] {N j k : ℕ}

def piece (N j : ℕ) (x : ℝ) :=
  sin (β N j) * sin (x * θ N j) / sin (θ N j) * mode N N j

def frequency (N k : ℕ) := (N:ℝ)+1-2*k

theorem component (p : j ≤ N) (k : ℕ) :
    measured N j k - measured N j (k+1) =
      2/((N+2:ℝ)*cos (tilt N)^2)*piece N j (frequency N k) := by
  let w := frequency N k * θ N j
  let u := (N+2:ℝ)*β N j
  have e : offset N j - 2*k*θ N j = w-u+θ N j := by unfold w u offset frequency; ring
  have f : offset N j - 2*↑(k+1:ℕ)*θ N j = w-u-θ N j := by push_cast; linarith
  have g : mode N N j = sin (u-β N j) := by
    rw [mode,show u-β N j=(N+1:ℝ)*β N j by unfold u; ring]
  have d : sin u = 0 := against _ _
  rw [measured,measured,e,f,cos_add (w-u),cos_sub (w-u),piece,g,sin_sub u,sin_sub w,
    d,mass]
  have h := theta_pos p
  have c := tilt_cos N
  unfold w
  field_simp
  ring

theorem profile (N k : ℕ) :
    delta (step (sector N).U) (port N 0) (port N (offset N)) k =
      2/((N+2:ℝ)*cos (tilt N)^2) *
        ∑ j ∈ range (N+1), piece N j (frequency N k) := by
  rw [difference,mul_sum]
  exact sum_congr rfl (fun _ h => component (Nat.le_of_lt_succ (mem_range.mp h)) k)

theorem best (N : ℕ) :
    delta (step (sector N).U) (port N 0) (port N (offset N)) 0 = (price N)⁻¹ := by
  rw [profile,show frequency N 0 = ↑(N+1:ℕ) by simp [frequency]]
  change _ * mix N (N+1) N = _
  have s := leading (le_refl N)
  have c := tilt_cos N
  rw [price,pow_add]
  field_simp
  linarith

theorem no_return (p : k < N) :
    delta (step (sector N).U) (port N 0) (port N (offset N)) (k+1) = 0 := by
  rw [profile]
  apply mul_eq_zero_of_right
  rcases le_total (2*(k+1)) (N+1) with q|q
  · have t : frequency N (k+1) = ↑(N+1-2*(k+1):ℕ) := by
      norm_num [frequency,Nat.cast_sub q]
    rw [t]
    exact diagonal N _ N (by omega) (by omega)
  have t : frequency N (k+1) = -↑(2*(k+1)-(N+1):ℕ) := by
    norm_num [frequency,Nat.cast_sub q]
  have u (x : ℝ) (j : ℕ) : piece N j (-x) = -piece N j x := by
    simp only [piece,neg_mul,sin_neg,mul_neg,neg_div]
  simp only [t,u,sum_neg_distrib]
  exact neg_eq_zero.mpr (diagonal N _ N (by omega) (by omega))

theorem optimum (N : ℕ) :
    ∃ b, (sector N).tune b = port N (offset N) ∧ ‖port N 0‖ = 1 ∧ ‖b‖ = 1 ∧
      (∀ k : ℕ, k < N → (sector N).probe (port N 0) b k = 0) ∧
      (sector N).probe (port N 0) b (-1) = 1/(2*price N) := by
  obtain ⟨b,h⟩ := (sector N).onto (port N (offset N))
  refine ⟨b,h,normalized N 0,by rw [← Polar.tune_norm (sector N),h,normalized],?_,?_⟩
  · intro k p
    have s := returned (sector N) (port N 0) b k
    rw [h,no_return p] at s
    exact (mul_eq_zero.mp ((mul_eq_zero.mp s.symm).resolve_left (by simp))).resolve_left two_ne_zero
  have s := first (sector N) (port N 0) b
  rw [h,best] at s
  rw [one_div,mul_inv]
  linarith

end ClockFlow.Spin
