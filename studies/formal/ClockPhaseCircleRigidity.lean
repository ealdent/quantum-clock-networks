import Formal.ClockPhaseCircleSupport

/-!
The regular spacing condition and the exact mass at zero also suffice. Equality in the mean kernel forces every required cosine moment to vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}
open Filter Topology


theorem grid_mean (d : ∑ i, w i = (m:ℝ)*atom w a) (e : OnGrid m w a) :
    average w a m = (m:ℝ)*(∑ i, w i) := by
  rw [d,← mul_assoc,atom,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · next q => rw [double,q];norm_num [peak];ring
  next q =>
    rw [mul_zero]
    by_cases h : w i = 0
    · rw [h,zero_mul]
    have t := product (a i) m
    rw [e i h] at t
    have l := (mul_eq_zero.mp (t.trans (by norm_num))).resolve_left (pow_ne_zero _ q)
    rw [l,mul_zero]

theorem recover (p : 0 < m) (g : Admissible m w a)
    (h : average w a m = (m:ℝ)*(∑ i, w i)) :
    Rule m w a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have k := lower g.moments (Nat.le_succ n)
  have y := step w a n
  rw [Nat.cast_succ] at h
  have z (j : ℕ) (hj : j ∈ range n) : 0 ≤ moment w a (j+1) :=
    g.moments _ (Nat.succ_pos _) (Nat.succ_lt_succ (mem_range.mp hj))
  have r : (∑ j ∈ range n, moment w a (j+1)) = 0 :=
    le_antisymm (by linarith only [h,k,y]) (sum_nonneg z)
  refine ⟨g.weights,fun l hl t => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  exact (sum_eq_zero_iff_of_nonneg z).mp r j (mem_range.mpr (Nat.lt_of_succ_lt_succ t))

theorem equality (p : 0 < m) (g : Admissible m w a) :
    score w a = (∑ i, w i) * constant m ↔
      ∑ i, w i = (m:ℝ)*atom w a ∧ OnGrid m w a := by
  have h : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => g.weights i
  rw [← polygon p]
  constructor
  · intro s
    obtain ⟨i,j⟩ := tight p g (regular m h) (total p _).symm s
    exact ⟨i,support g.weights j⟩
  rintro ⟨r,k⟩
  exact le_antisymm (bound p g (regular m h) (total p _).symm)
    (bound p (admissible p h) (recover p g (grid_mean r k)) (total p _))

end ClockNetwork.PhaseCircle
