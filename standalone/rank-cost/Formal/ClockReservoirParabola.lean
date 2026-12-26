import Formal.ClockReservoirInstrument

/-!
Choose a quadratic amplitude on a finite energy ladder.
Use exact finite differences to evaluate the norm and
the one-step overlap, including the terminal zeros.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable (n : ℕ) [NeZero n]

def step (n : ℕ) := (n:ℝ)+1
def height (s k : ℝ) := (k+1)*(s-(k+1))
def mass (s : ℝ) := s*(s-1)*(s+1)*(s^2+1)/30
def adjacent (s : ℝ) := s*(s-2)*(s-1)*(s+1)*(s+2)/30

theorem large : 2 ≤ step n := by
  have w : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.one_le
  rw [step];linarith
theorem mass_pos : 0 < mass (step n) := by
  have a : 0 < step n := by linarith [large n]
  have b : 0 < step n - 1 := by linarith [large n]
  unfold mass; positivity

omit [NeZero n] in
theorem telescope (f g : ℝ → ℝ) (z : g 0 = 0)
    (h : ∀ k, f k = g (k+1)-g k) :
    ∑ i : Fin n, f (i:ℕ) = g n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i:ℝ))]
  simp_rw [h]
  have w := sum_range_sub (fun i : ℕ => g i) n
  simpa only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,z,sub_zero] using w

omit [NeZero n] in
theorem sum_square :
    ∑ i : Fin n, height (step n) i.val ^ 2 = mass (step n) := by
  let s := step n
  let g (k : ℝ) := k*(k+1)*
    (10*s^2*k + 5*s^2 - 15*s*k^2 - 15*s*k + 6*k^3 + 9*k^2 + k - 1)/30
  refine (telescope n (fun i => height s i ^ 2) g (by simp [g]) ?_).trans ?_
  · intro k; unfold height g; ring
  unfold g mass s step; ring

omit [NeZero n] in
theorem sum_neighbor :
    ∑ i : Fin n, height (step n) i.val * height (step n) (i.val+1:ℝ) =
      adjacent (step n) := by
  let s := step n
  let g (k : ℝ) := k*(k+1)*(k+2)*(10*s^2-15*s*k-15*s+6*k^2+12*k+2)/30
  refine (telescope n (fun i => height s i * height s (i+1)) g (by simp [g]) ?_).trans ?_
  · intro k; unfold height g; ring
  unfold g adjacent s step; ring

end ClockNetwork.Reservoir
