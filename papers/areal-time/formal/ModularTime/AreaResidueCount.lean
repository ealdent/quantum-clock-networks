import ModularTime.AreaReadCircle

/-! Round upward on a fixed residue class. The integrand counts the levels
strictly below the price floor. The sum cuts off as soon as the last level suffices. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseLattice
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Finset
variable {s r d u : ℝ} {n : ℕ}

def hit (s r d : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  if √(s*(r+k*d)) < u then 1 else 0

def liftCost (s r d : ℝ) (n : ℕ) (u : ℝ) :=
  s+r+d*∑ k ∈ range n, hit s r d k u

def price (s r d : ℝ) (n : ℕ) :=
  s+r+d*∑ k ∈ range n, max (1-√(s*(r+k*d))) 0

structure Ready (s r d : ℝ) (n : ℕ) : Prop where
  pos : 0 < s
  cap : s ≤ 1
  step : 0 < d
  residue : r ∈ Icc (0:ℝ) d
  cut : 1 ≤ s*(r+n*d)

theorem lattice_count (h : Ready s r d n) (hu : u ∈ Icc (0:ℝ) 1) :
    liftCost s r d n u = s+r+d*↑⌈(u^2/s-r)/d⌉₊ := by
  have hs := h.pos
  have hd := h.step
  have hr := h.residue.1
  have hc : ⌈(u^2/s-r)/d⌉₊ ≤ n := by
    rw [Nat.ceil_le,div_le_iff₀ hd,sub_le_iff_le_add,div_le_iff₀ hs]
    linarith only [h.cut,pow_le_one₀ hu.1 hu.2 (n := 2)]
  have he (k : ℕ) : √(s*(r+k*d)) < u ↔ k < ⌈(u^2/s-r)/d⌉₊ := by
    rw [sqrt_lt (by positivity) hu.1,Nat.lt_ceil,lt_div_iff₀ hd,
      lt_sub_iff_add_lt,lt_div_iff₀ hs]
    rw [add_comm ((k:ℝ)*d),mul_comm (r+k*d)]
  have hm : (range n).filter (fun k : ℕ => √(s*(r+k*d)) < u) = range ⌈(u^2/s-r)/d⌉₊ := by
    ext k
    simp only [mem_filter,Finset.mem_range,he]
    exact and_iff_right_of_imp (fun ht => ht.trans_le hc)
  rw [liftCost]
  simp only [hit,sum_boole,hm,card_range]

end ModularTime.Gowdy.HistoryReader.PhaseLattice
