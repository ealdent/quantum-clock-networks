import Formal.ClockOddPeakBound

/-!
Fold the equally weighted vertices of an odd regular polygon onto the real axis. The zero-angle node has half the mass of every other node.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPeak
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First)
open UnitaryClock (Model)
open Filter Topology
variable {X : Type} [Fintype X] {p q f g c r : X → ℝ}
variable {d m k n j : ℕ} {t a b : ℝ}
open Real (cos sin arccos)
open scoped Real
open scoped ComplexConjugate
variable {θ : X → ℝ} {R : ℝ}

def angle (m i : ℕ) := i * BandClock.tick m
def angles (k : ℕ) (i : Fin (k+1)) := angle (2*k+1) i.val
def law (k : ℕ) (i : Fin (k+1)) : ℝ :=
  (if i.val = 0 then 1 else 2) / ((2*k+1:ℕ):ℝ)

theorem positive (k : ℕ) (i : Fin (k+1)) : 0 < law k i := by
  rw [law]
  split <;> positivity

theorem folded (k : ℕ) (g : ℕ → ℝ) (r : ∀ j ≤ 2*k+1, g (2*k+1-j) = g j) :
    ∑ i : Fin (k+1), law k i * g i.val =
      (∑ i ∈ Finset.range (2*k+1), g i) / ((2*k+1:ℕ):ℝ) := by
  have b : ∑ i ∈ Finset.range k, g (k+1+i) = ∑ i ∈ Finset.range k, g (i+1) := by
    rw [← sum_range_reflect (fun i => g (k+1+i)) k]
    apply sum_congr rfl
    intro i e
    have := mem_range.mp e
    rw [show k+1+(k-1-i) = 2*k+1-(i+1) by omega,r _ (by omega)]
  rw [Fin.sum_univ_succ,show 2*k+1=k+1+k by omega,sum_range_add,b,sum_range_succ',
    ← Fin.sum_univ_eq_sum_range (fun i => g (i+1))]
  simp only [law,Fin.val_zero,Fin.val_succ,if_true,Nat.succ_ne_zero,if_false,
    div_mul_eq_mul_div,one_mul,← sum_div,← mul_sum,show 2*k+1=k+1+k by omega]
  ring

theorem normalized (k : ℕ) : ∑ i, law k i = 1 := by
  have q := folded k (fun _ => 1) (fun _ _ => rfl)
  simpa [div_self (show 2*(k:ℝ)+1 ≠ 0 by positivity)] using q

theorem symmetry (k n : ℕ) (j : ℕ) (w : j ≤ 2*k+1) :
    cos (n * angle (2*k+1) (2*k+1-j)) = cos (n * angle (2*k+1) j) := by
  have t : angle (2*k+1) (2*k+1-j) = 2*π - angle (2*k+1) j := by
    rw [angle,angle,Nat.cast_sub w,sub_mul,BandClock.tick,
      mul_div_cancel₀ _ (by positivity : ((2*k+1:ℕ):ℝ) ≠ 0)]
  rw [t,mul_sub,Real.cos_nat_mul_two_pi_sub]

end ClockNetwork.OddPeak
