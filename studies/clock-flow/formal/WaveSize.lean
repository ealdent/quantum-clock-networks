import ClockFlow.Tent

/-! N pulses on either side. Horizontal separation is of order
one over N. The interval of change in calibrated units is of order
one over N squared. -/
noncomputable section
namespace ClockFlow.Golden.Waves
open Finset
variable {a x y u v h k t : ℝ} {N : ℕ} {i j m n : ℤ}

def cut (N : ℕ) (t : ℝ) (i : ℤ) := max 0 (((N:ℝ)-|(i:ℝ)|)*t)
def slope (N : ℕ) : ℝ := 1-1/(N:ℝ)
def site (a : ℝ) (i m : ℤ) : ℝ := i*a+m

structure Scale (N : ℕ) (t : ℝ) : Prop where
  large : (2:ℝ) ≤ N
  exactSize : 40*(N:ℝ)^2*t = 1

theorem actual {N : ℕ} (h : 2 ≤ N) : Scale N (1/(40*(N:ℝ)^2)) := by
  exact ⟨by exact_mod_cast h,by field_simp⟩

theorem Scale.pos (s : Scale N t) : 0 < t :=
  pos_of_mul_pos_right (by rw [s.exactSize]; norm_num : 0 < 40*(N:ℝ)^2*t) (by positivity)

theorem Scale.radius (s : Scale N t) : N*t ≤ 1/40 := by
  have l := s.large
  linarith [s.exactSize,mul_le_mul_of_nonneg_right
    (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith) s.pos.le]

theorem Scale.half (s : Scale N t) : 1/2 ≤ slope N := by
  have p : 0 < (N:ℝ) := by linarith [s.large]
  unfold slope
  have l : 1/(N:ℝ) ≤ 1/2 := (div_le_iff₀ p).mpr (by linarith [s.large])
  linarith

theorem Scale.squeeze (N : ℕ) : slope N < 1 ∨ N = 0 := by
  by_cases k : N = 0
  · exact Or.inr k
  · exact Or.inl (sub_lt_self _ (by positivity))

theorem Scale.thin (s : Scale N t) : slope N < 1 := by
  refine (Scale.squeeze N).resolve_right ?_
  intro e
  have := s.large
  norm_num [e] at this

theorem Scale.low (s : Scale N t) : 0 ≤ slope N := by linarith [s.half]

theorem Scale.small (s : Scale N t) (i : ℤ) : cut N t i ≤ N*t := by
  unfold cut
  exact max_le (mul_nonneg (Nat.cast_nonneg _) s.pos.le)
    (mul_le_mul_of_nonneg_right (sub_le_self _ (abs_nonneg _)) s.pos.le)

theorem Scale.center (s : Scale N t) : cut N t 0 = N*t := by
  simp [cut,max_eq_right (mul_nonneg (Nat.cast_nonneg _) s.pos.le)]

theorem Scale.vanish (s : Scale N t) (b : (N:ℤ) ≤ |i|) : cut N t i = 0 := by
  have u : (N:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast b
  exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) s.pos.le)

theorem Scale.jump (s : Scale N t) (i : ℤ) : |cut N t (i+1)-cut N t i| ≤ t := by
  unfold cut
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  apply max_le (by simpa using s.pos.le)
  rw [← sub_mul,abs_mul,abs_of_pos s.pos,show (N:ℝ)-|((i+1:ℤ):ℝ)|-((N:ℝ)-|(i:ℝ)|) =
    |(i:ℝ)|-|((i+1:ℤ):ℝ)| by ring]
  apply mul_le_of_le_one_left s.pos.le
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  simp

end ClockFlow.Golden.Waves
