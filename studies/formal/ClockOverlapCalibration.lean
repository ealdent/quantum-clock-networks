import Formal.ClockOverlapBlocks

/-! No physical projection onto the intended configurations is needed.
A bound on energy excess pays both for any wrong sign on the legal
part of the wave and for the entire weight of the other words. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident
open Resident.Ring (Mask Legal count coords)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {q : Mask n} {μ κ : ℝ}

structure Setting (q : Mask n) (μ κ : ℝ) : Prop where
  cost : loop (test q) = -1 → Gap shift (test q) κ
  positive : 0 < μ
  small : μ < κ
  low : κ ≤ 2

theorem safe (h : 2 ≤ n) (q : Mask n) :
    Setting q (1/(2*n^2)) (1/(n:ℝ)^2) := by
  have p : (1:ℝ) < n := by exact_mod_cast h
  have r : 0 < (n:ℝ)^2 := by nlinarith
  refine ⟨?_,by positivity,?_,?_⟩
  · intro odd
    letI : Nonempty (Legal n) := ⟨coords (true,0)⟩
    have k := basic shift (test q) (single h) odd
    rw [count,Nat.cast_mul,Nat.cast_ofNat,show (4:ℝ)/(2*n)^2 = 1/(n:ℝ)^2 by
      rw [mul_pow]; ring] at k
    exact k
  · exact one_div_lt_one_div_of_lt r (by linarith)
  · rw [div_le_iff₀ r]; nlinarith

def margin (μ κ : ℝ) := min μ (κ - μ)
def baseCost (q : Mask n) (μ : ℝ) := floor (test q) μ
def loss (q : Mask n) (f : State n) :=
  wrong (test q) (restrict f) + Law.mass (extras f)

theorem loss_nn (q : Mask n) (f : State n) : 0 ≤ loss q f :=
  add_nonneg (incorrect _ _) (Law.positive_mass _)

theorem positive_margin (k : Setting q μ κ) : 0 < margin μ κ :=
  lt_min k.positive (sub_pos.mpr k.small)

theorem cap (k : Setting q μ κ) : baseCost q μ + margin μ κ ≤ 2 := by
  have a : baseCost q μ ≤ μ := by
    rw [baseCost,floor]
    split
    · exact le_rfl
    · exact k.positive.le
  have b : margin μ κ ≤ κ - μ := min_le_right _ _
  linarith [k.low]

variable (h : 2 ≤ n)

theorem excess (k : Setting q μ κ) (f : State n) :
    baseCost q μ * Law.mass f + margin μ κ * loss q f ≤ level h q μ f := by
  rw [level_split,mass_split f,loss]
  have a := tolerance (μ := μ) k.cost (restrict f)
  have b := (mul_le_mul_of_nonneg_right (cap k) (Law.positive_mass (extras f))).trans
    (expensive h q μ k.positive.le f)
  unfold baseCost margin at *
  linarith only [a,b]

theorem least (k : Setting q μ κ) (f : State n) :
    baseCost q μ * Law.mass f ≤ level h q μ f :=
  (le_add_of_nonneg_right (mul_nonneg (positive_margin k).le (loss_nn q f))).trans
    (excess h k f)

theorem at_floor (k : Setting q μ κ) {f : State n}
    (t : level h q μ f = baseCost q μ * Law.mass f) :
    extras f = 0 ∧ Minimum shift (test q) μ (restrict f) := by
  have z : loss q f = 0 := by
    have b := excess h k f
    rw [t] at b
    by_contra ne
    have := mul_pos (positive_margin k) (lt_of_le_of_ne (loss_nn q f) (Ne.symm ne))
    linarith
  rw [loss,add_eq_zero_iff_of_nonneg (incorrect _ _) (Law.positive_mass _),Law.zero_mass] at z
  letI : Nonempty (Legal n) := ⟨coords (true,0)⟩
  refine ⟨z.2,(min_iff (single h) k.cost k.positive k.small _).mpr ?_⟩
  rw [level_split,mass_split f,z.2] at t
  simpa [level,Law.inner,Law.mass,baseCost] using t

theorem exists_floor (q : Mask n) (μ : ℝ) :
    ∃ f : State n, 0 < Law.mass f ∧ level h q μ f = baseCost q μ * Law.mass f := by
  letI : Nonempty (Legal n) := ⟨coords (true,0)⟩
  obtain ⟨u,size,_,e⟩ := attained (single h) (test q) μ
  refine ⟨extend u,?_⟩
  rw [(realization h q μ u).1,(realization h q μ u).2]
  exact ⟨sum_pos (fun x _ => by rw [size]; norm_num) univ_nonempty,e⟩

end ClockNetwork.Overlap.Book
