import Formal.ClockFullPeriodWeights

/-!
The weighted characters vanish at every internal lag except 1 and d, which have conjugate nonzero values. The nonzero first moment ensures a positive normalization.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FullPeriod
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : ℕ → X → ℂ} {U : Mat X} {v : X → ℂ}
variable {d n i j l m : ℕ} {z : ℂ}
variable {k : Fin (d+1)}

def moment (k : Fin (d+1)) (z : ℂ) (l : ℕ) :=
  ∑ i, (raw k z i : ℂ) * BandClock.node i ^ l

theorem moments (k : Fin (d+1)) (z : ℂ) (p : 0 < j) (q : j ≤ d) :
    moment k z j = z * (if 1=j then ((d+1:ℕ):ℂ) else 0) +
      conj z * (if j=d then ((d+1:ℕ):ℂ) else 0) := by
  have r : 0 < d := by omega
  have e (i : Fin (d+1)) :
      (raw k z i : ℂ) * BandClock.node i ^ j =
      z * (conj (BandClock.node i) * BandClock.node i ^ j) +
      conj z * BandClock.node i ^ (j+1) - (mark z k : ℂ) * BandClock.node i ^ j := by
    rw [split,pow_succ]
    ring
  simp only [moment,e,sum_sub_distrib,sum_add_distrib,← mul_sum,edge r q,wrap q,
    orthogonal p q,mul_zero,sub_zero]

theorem first (k : Fin (d+1)) (z : ℂ) (q : 2 ≤ d) :
    moment k z 1 = z * ((d+1:ℕ):ℂ) := by
  rw [moments _ _ one_pos (by omega),if_pos rfl,if_neg (by omega),mul_zero,add_zero]

theorem positive (h : Minimum k z) (p : z ≠ 0) (q : 2 ≤ d) : 0 < mass k z := by
  have u : ∀ i ∈ univ, 0 ≤ raw k z i := fun i _ => h i
  refine lt_of_le_of_ne (sum_nonneg u) ?_
  intro w
  have e := (sum_eq_zero_iff_of_nonneg u).mp w.symm
  have r : moment k z 1 = 0 := sum_eq_zero fun i y => by rw [e i y,Complex.ofReal_zero,zero_mul]
  rw [first k z q] at r
  exact (mul_ne_zero p (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))) r

theorem omit_zero (k : Fin (d+1)) (z : ℂ) (j : ℕ) :
    moment k z j =
      ∑ i, (raw k z (k.succAbove i) : ℂ) * BandClock.node (k.succAbove i) ^ j := by
  rw [moment,Fin.sum_univ_succAbove _ k,raw,sub_self,Complex.ofReal_zero,zero_mul,zero_add]

end ClockNetwork.FullPeriod
