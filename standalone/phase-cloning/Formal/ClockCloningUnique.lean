import Formal.ClockCloningInterference

/-!
At a finite frontier parameter there is just one successful map of maximal acceptance. Its Kraus representation need not be unique.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Unique

variable {F : J → Matrix3 d}

theorem off_diagonal (h : 0 ≤ a) (g : Optimal F a) {s t : Shift d} (v : s ≠ t) :
    coefficients F a s t = 0 := by
  by_contra! n
  obtain ⟨x,y⟩ := supported h (on_line h g) _ _ n
  rcases x with rfl|rfl <;> rcases y with rfl|rfl
  · exact v rfl
  · exact n (independent h g (distinct_iff.mp v))
  · exact n (by rw [symmetry,independent h g (distinct_iff.mp (Ne.symm v)),map_zero])
  exact v rfl

theorem table (h : 0 ≤ a) (g : Optimal F a) (s t : Shift d) :
    coefficients F a s t =
      if s = t then ((multiplicity s / Cloning.peak d a:ℝ):ℂ) else 0 := by
  split
  next e => rw [← e,diagonal h g]
  next e => exact off_diagonal h g e

theorem unique (h : 0 ≤ a) (g : Optimal F a) :
    choi F = choi (place d a) := by
  funext i j k m u v
  have w := example_map (d:=d) h
  rw [factorization h (on_line h g),factorization h (on_line h w),table h g,table h w]

def output (F : J → Matrix3 d) (ρ : ZMod d → ZMod d → ℂ) (j k u v : ZMod d) :=
  ∑ r, ∑ i, ∑ m, F r i j k * ρ i m * conj (F r m u v)

theorem via_choi (ρ : ZMod d → ZMod d → ℂ) (j k u v : ZMod d) :
    output F ρ j k u v = ∑ i, ∑ m, choi F i j k m u v * ρ i m := by
  unfold output choi
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [sum_mul,mul_right_comm]

theorem unique_map (h : 0 ≤ a) (g : Optimal F a) :
    output F = output (place d a) := by
  funext ρ j k u v
  rw [via_choi,via_choi,unique h g]

end Unique

end ClockNetwork.Cloning
