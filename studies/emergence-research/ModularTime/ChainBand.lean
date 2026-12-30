import ModularTime.ChainCoefficients

noncomputable section
namespace ModularTime.Harmonics
open Real Set MeasureTheory Filter Topology

variable {m n k p : ℕ} {f g : ℝ → ℝ}

/-- Sine coefficients vanish strictly above n. -/
structure Low (n : ℕ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  zero : ∀ k : ℕ, n < k → int (fun t => f t*S k t) = 0

theorem int_add (c : Continuous f) (d : Continuous g) :
    int (fun t => f t+g t) = int f + int g :=
  integral_add (integrable c) (integrable d)

theorem Low.mono (h : Low n f) (e : n ≤ m) : Low m f :=
  ⟨h.cont,fun k s => h.zero k (lt_of_le_of_lt e s)⟩

theorem Low.add (h : Low n f) (l : Low n g) : Low n (fun t => f t+g t) := by
  refine ⟨h.cont.add l.cont,fun k e => ?_⟩
  simp only [add_mul]
  rw [int_add (h.cont.mul (scont k)) (l.cont.mul (scont k)),h.zero _ e,l.zero _ e,add_zero]

theorem Low.mul (h : Low n f) (c : ℝ) : Low n (fun t => c*f t) := by
  refine ⟨continuous_const.mul h.cont,fun k e => ?_⟩
  simp only [mul_assoc,int,integral_const_mul]
  change c*int (fun t => f t*S k t) = _
  rw [h.zero _ e,mul_zero]

theorem Low.sub (h : Low n f) (l : Low n g) : Low n (fun t => f t-g t) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using h.add (l.mul (-1))

theorem cos_zero {n : ℕ} (e : 0 < n) : int (C n) = 0 := by
  simpa only [int,C,Int.cast_natCast,if_neg (show (n:ℤ) ≠ 0 by omega)] using cos_int n

theorem sine_orth {n k : ℕ} (e : n < k) : int (fun t => S n t*S k t) = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e.le
  rw [Nat.add_comm n i]
  simp only [sin_pair,int,integral_div,
    integral_sub (integrable (ccont i)) (integrable (ccont (i+2*n)))]
  change (int (C i)-int (C (i+2*n)))/2 = _
  rw [cos_zero (by omega),cos_zero (by omega),sub_self,zero_div]

theorem sine_diag (e : 0 < n) : int (fun t => S n t*S n t) = π/2 := by
  have w : (fun t => S n t*S n t) = fun t => (1-C (2*n) t)/2 := by
    funext t
    simpa [C] using sin_pair n 0 t
  rw [w,int,integral_div,integral_sub (integrable continuous_const)
    (integrable (ccont (2*n)))]
  have c := cos_zero (show 0 < 2*n by omega)
  unfold int at c
  rw [c,sub_zero,← intervalIntegral.integral_of_le pi_pos.le]
  simp

theorem sine_low (n : ℕ) : Low n (S n) :=
  ⟨scont n,fun _ h => sine_orth h⟩

theorem sc_diff (m n : ℕ) : Low (max m n) (fun t => sin ((m:ℝ)*t-n*t)) := by
  rcases le_total n m with h|h
  · have w : (fun t : ℝ => sin ((m:ℝ)*t-n*t)) = S (m-n) := by
      funext t
      rw [S,Nat.cast_sub h,sub_mul]
    rw [w]
    exact (sine_low _).mono (by omega)
  have w : (fun t : ℝ => sin ((m:ℝ)*t-n*t)) = fun t => -1*S (n-m) t := by
    funext t
    rw [S,Nat.cast_sub h,sub_mul,neg_one_mul,← sin_neg,neg_sub]
  rw [w]
  exact ((sine_low _).mono (by omega)).mul _

theorem sc_eq (m n : ℕ) : (fun t => S m t*C n t) =
    (fun t => (1/2:ℝ)*S (m+n) t + 1/2 * sin ((m:ℝ)*t-n*t)) := by
  funext t
  simp only [C,S,Nat.cast_add,add_mul,sin_add,sin_sub]
  ring

theorem sc_low (m n : ℕ) : Low (m+n) (fun t => S m t*C n t) := by
  rw [sc_eq]
  exact ((sine_low _).mul _).add (((sc_diff m n).mono (by omega)).mul _)

end ModularTime.Harmonics

