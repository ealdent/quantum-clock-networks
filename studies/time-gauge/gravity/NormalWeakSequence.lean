import NormalWeakPair

/-! # One fixed smooth tilt and two uniformly vanishing probe sequences -/
noncomputable section
namespace ADM.Quantum.NormalField.Weak
open TorusSpace Wheeler HJ Weight Shear MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 210000

def frequencies : Frequencies where
  seq j := (j+2)^2
  incr := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  first := fun j => by
    rw [sq]
    exact le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))

def fixed : R := Shear.slope (Shear.sparse frequencies)

def rate (j : ℕ) : ℝ := frequencies.seq j

def zoom (j : ℕ) : ℝ := rate j ^ (2*(j+1)+1)

def small (j : ℕ) : ℝ := (2 + Real.pi / 2) / ((j:ℝ)+2)

def testA (j : ℕ) (x : ℝ) := radial (zoom j) x / rate j ^ 2

def testB (j : ℕ) (x : ℝ) := phase (zoom j) x / rate j

theorem rate_sq (j : ℕ) : rate j = ((j:ℝ)+2)^2 := by
  simp only [rate,frequencies,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]

theorem rate_ge (j : ℕ) : 1 ≤ rate j := by
  rw [rate_sq]
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

theorem rate_pos (j : ℕ) : 0 < rate j := zero_lt_one.trans_le (rate_ge j)

theorem zoom_ge (j : ℕ) : 1 ≤ zoom j := one_le_pow₀ (rate_ge j)

theorem fixed_coef (j : ℕ) : coef fixed (frequencies.seq j) * zoom j = rate j := by
  rw [fixed,sparse_coef,zoom,pow_succ]
  change (rate j ^ (2*(j+1)))⁻¹ * (rate j ^ (2*(j+1)) * rate j) = _
  exact inv_mul_cancel_left₀ (pow_ne_zero _ (rate_pos j).ne') _

theorem small_pos (j : ℕ) : 0 < small j := by unfold small; positivity

theorem small_limit : Tendsto small atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem a_bound (j : ℕ) (x : ℝ) : |testA j x| ≤ small j := by
  have h := rate_pos j
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hl : Real.log (zoom j) ≤ 2*((j:ℝ)+2) * rate j := by
    rw [zoom,Real.log_pow]
    push_cast
    refine mul_le_mul ?_ ((Real.log_le_sub_one_of_pos h).trans (by linarith))
      (Real.log_nonneg (rate_ge j)) (by positivity)
    linarith
  rw [testA,abs_div,abs_of_pos (sq_pos_of_pos h)]
  refine (div_le_div_of_nonneg_right ((radial_bound (zoom_ge j) x).trans hl)
    (sq_nonneg _)).trans ?_
  rw [small,rate_sq]
  field_simp
  nlinarith [Real.pi_pos]

theorem b_bound (j : ℕ) (x : ℝ) : |testB j x| ≤ small j := by
  rw [testB,abs_div,abs_of_pos (rate_pos j)]
  refine (div_le_div_of_nonneg_right (phase_bound _ _) (rate_pos j).le).trans ?_
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  rw [small,rate_sq]
  field_simp
  nlinarith [Real.pi_pos]

theorem a_deriv (j : ℕ) (x : ℝ) :
    rate j ^ 2 * x * deriv (testA j) x = window x - window (zoom j * x) := by
  unfold testA
  rw [((radial_deriv (zoom j) x).div_const (rate j ^ 2)).deriv,
    ← recover_window,(radial_deriv _ _).deriv]
  have := rate_pos j
  field_simp

theorem b_deriv (j : ℕ) (x : ℝ) :
    coef fixed (frequencies.seq j) * deriv (testB j) x = window (zoom j * x) := by
  unfold testB
  rw [((phase_deriv (zoom j) x).div_const (rate j)).deriv,← mul_div_assoc,
    ← mul_assoc,fixed_coef]
  have := rate_pos j
  field_simp

theorem combined (j : ℕ) (x : ℝ) :
    rate j ^ 2 * x * deriv (testA j) x +
      coef fixed (frequencies.seq j) * deriv (testB j) x = window x := by
  rw [a_deriv,b_deriv,sub_add_cancel]

#print axioms rate_sq
#print axioms rate_ge
#print axioms rate_pos
#print axioms zoom_ge
#print axioms fixed_coef
#print axioms small_pos
#print axioms small_limit
#print axioms a_bound
#print axioms b_bound
#print axioms a_deriv
#print axioms b_deriv
#print axioms combined
end ADM.Quantum.NormalField.Weak
