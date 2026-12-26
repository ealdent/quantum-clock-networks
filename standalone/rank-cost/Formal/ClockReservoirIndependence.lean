import Formal.ClockReservoirEnergy

/-!
All mixed centered moments of two different ladder
positions vanish. The only diagonal contribution to
the variance is the explicit one-ladder second moment.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) [NeZero n]

def expect (f : Rack I n → ℝ) := ∑ x, Complex.normSq (reference n I x) * f x

omit [NeZero n] in
theorem factored (f : I → Fin n → ℝ) :
    expect n (fun x => ∏ i, f i (x i)) =
      ∏ i, ∑ k, Complex.normSq (wave n k) * f i k := by
  rw [Fintype.prod_sum (fun i k => Complex.normSq (wave n k) * f i k)]
  unfold expect
  simp only [reference,tensor,map_prod,prod_mul_distrib]

def atIndex (i j : I) (f : Fin n → ℝ) (k : Fin n) :=
  if i = j then f k else 1

omit [NeZero n] in
theorem one_site (i : I) (f : Fin n → ℝ) (x : Rack I n) :
    ∏ j, atIndex n i j f (x j) = f (x i) := by
  rw [Fintype.prod_eq_single i]
  · simp [atIndex]
  intro j e
  simp [atIndex,Ne.symm e]

theorem average (i : I) (f : Fin n → ℝ) :
    expect n (fun x => f (x i)) = ∑ k, Complex.normSq (wave n k) * f k := by
  have a := factored n (fun j => atIndex n i j f)
  simp only [one_site] at a
  rw [a,Fintype.prod_eq_single i]
  · simp [atIndex]
  intro j e
  simp only [atIndex,if_neg (Ne.symm e),mul_one]
  exact normalized n

theorem covariance (i j : I) :
    expect n (fun x => position n (x i) * position n (x j)) =
      if i=j then spread n else 0 := by
  by_cases h : i=j
  · subst j
    simp only [if_true,← sq]
    exact (average n i (fun k => position n k ^ 2)).trans (second n)
  have w := factored n (fun a k =>
    atIndex n i a (position n) k * atIndex n j a (position n) k)
  simp only [prod_mul_distrib,one_site] at w
  rw [if_neg h,w]
  apply prod_eq_zero (mem_univ i)
  simp only [atIndex,if_true,if_neg (Ne.symm h),mul_one,centered]

end ClockNetwork.Reservoir
