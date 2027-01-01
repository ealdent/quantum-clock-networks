import TorusGravitonBase

/-! # Stable decoding of the signed hyperbolic-tangent signal -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
open AntiWick.Infinite (neutral End)
namespace Sample
variable {n : ℕ} {T t ε y : ℝ}

def signal (t : ℝ) : ℝ := -Real.tanh t

theorem tanh_derivative (t : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := by
  rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from
    funext Real.tanh_eq_sinh_div_cosh]
  have e := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  simpa only [← sq,Real.cosh_sq_sub_sinh_sq,one_div] using e

theorem signal_cont : Continuous signal :=
  continuous_iff_continuousAt.mpr fun t => (tanh_derivative t).neg.continuousAt

theorem signal_anti : StrictAnti signal := by
  have h : StrictMono Real.tanh := strictMono_of_deriv_pos fun t => by
    rw [(tanh_derivative t).deriv]
    exact inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos t))
  exact fun _ _ hxy => neg_lt_neg (h hxy)

theorem ordered_gap {r : ℝ} (hr : |r| ≤ T) (ht : |t| ≤ T) (hrt : r ≤ t) :
    t - r ≤ Real.cosh T ^ 2 * (signal r - signal t) := by
  have hd : Differentiable ℝ Real.tanh := fun z => (tanh_derivative z).differentiableAt
  have hder (z : ℝ) (hz : z ∈ interior (Set.Icc (-T) T)) :
      (Real.cosh T^2)⁻¹ ≤ deriv Real.tanh z := by
    have hs : |z| ≤ T := abs_le.mpr (show z ∈ Set.Icc (-T) T from interior_subset hz)
    rw [(tanh_derivative z).deriv]
    exact inv_anti₀ (sq_pos_of_pos (Real.cosh_pos z))
      (pow_le_pow_left₀ (Real.cosh_pos z).le (Real.cosh_le_cosh.mpr
        (hs.trans (le_abs_self T))) 2)
  have e := (convex_Icc (-T) T).mul_sub_le_image_sub_of_le_deriv hd.continuous.continuousOn
    hd.differentiableOn hder r (abs_le.mp hr) t (abs_le.mp ht) hrt
  rw [inv_mul_le_iff₀ (sq_pos_of_pos (Real.cosh_pos T))] at e
  simpa only [signal,neg_sub_neg] using e

theorem signal_gap {r : ℝ} (hr : |r| ≤ T) (ht : |t| ≤ T) :
    |r-t| ≤ Real.cosh T ^ 2 * |signal r - signal t| := by
  rcases le_total r t with h|h
  · rw [abs_sub_comm r,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (signal_anti.antitone h))]
    exact ordered_gap hr ht h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (signal r),
      abs_of_nonneg (sub_nonneg.mpr (signal_anti.antitone h))]
    exact ordered_gap ht hr h

/-- The detector reports a value in [-1,1]. First project it to the known
time window, then invert the strictly decreasing signal. -/
def clampSignal (T y : ℝ) := max (signal T) (min y (signal (-T)))
def decode (T y : ℝ) := Function.invFun signal (clampSignal T y)

theorem decode_spec (hT : 0 ≤ T) (y : ℝ) :
    |decode T y| ≤ T ∧ signal (decode T y) = clampSignal T y := by
  have h : -T ≤ T := by linarith
  have hz : clampSignal T y ∈ Set.Icc (signal T) (signal (-T)) :=
    ⟨le_max_left _ _,max_le (signal_anti.antitone h) (min_le_right _ _)⟩
  obtain ⟨z,hz',he⟩ := intermediate_value_Icc' h signal_cont.continuousOn hz
  rw [decode,← he,Function.leftInverse_invFun signal_anti.injective z]
  exact ⟨abs_le.mpr hz',rfl⟩

theorem decode_bound (ht : |t| ≤ T) (y : ℝ) :
    |decode T y - t| ≤ Real.cosh T ^ 2 * |y - signal t| := by
  obtain ⟨hs,hc⟩ := decode_spec ((abs_nonneg _).trans ht) y
  refine (signal_gap hs ht).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [hc,clampSignal]
  have h : signal T ≤ signal t := signal_anti.antitone (abs_le.mp ht).2
  have h' : signal t ≤ signal (-T) := signal_anti.antitone (abs_le.mp ht).1
  rcases le_total y (signal (-T)) with h₁ | h₁
  · rw [min_eq_left h₁]
    rcases le_total (signal T) y with h₂|h₂
    · rw [max_eq_right h₂]
    rw [max_eq_left h₂,abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (h₂.trans h))]
    linarith
  rw [min_eq_right h₁,max_eq_right (h.trans h'),abs_of_nonneg (sub_nonneg.mpr h'),
    abs_of_nonneg (sub_nonneg.mpr (h'.trans h₁))]
  linarith

@[simp] theorem decode_signal (ht : |t| ≤ T) : decode T (signal t) = t := by
  have h := decode_bound ht (signal t)
  apply sub_eq_zero.mp
  simpa using h

#print axioms tanh_derivative
#print axioms signal_gap
#print axioms decode_bound

end Sample
end ADM.Quantum.Osgood.Pair
