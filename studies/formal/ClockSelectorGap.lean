import Formal.ClockSelectorWave

/-!
One empty pair and the first path wave are explicit competitors.
Their lower quotient is the exact gap in the full space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ)

def quotients (m : ℕ) : Set ℝ :=
  {r | ∃ u : Sides m X → ℂ, dot (prepared P (m+1)) u = 0 ∧ 0 < weight u ∧
    (energy P a u - total (m+1) δ * weight u) / weight u = r}

theorem empty_rate (hm : 0 < m) : a-δ ∈ quotients P a m := by
  let j : Cut m := ⟨m-1,by omega⟩
  have h : j.val < m := Nat.sub_lt hm (by decide)
  refine ⟨vacant P j,vacancy_orth P j h,by rw [vacancy_unit];norm_num,?_⟩
  have e : (j.val:ℝ) = m-1 := by simpa using (Nat.cast_sub (show 1 ≤ m from hm) : ((m - 1 : ℕ):ℝ) = _ )
  rw [vacancy_energy P a j h,vacancy_unit,e]
  ring

theorem wave_rate (hm : 0 < m) : a*rate m ∈ quotients P a m := by
  refine ⟨varying P (firstMode m),(vary_orth ..).mpr (centered hm),
    by rw [vary_mass];exact positive_mode hm,?_⟩
  rw [vary_energy,vary_mass,first_mode hm,div_eq_iff (positive_mode hm).ne']
  ring

theorem gap (s : SymmetricOp G) (k : Lower G 1) (hm : 0 < m) (d : 0 ≤ δ) (h : δ ≤ a) :
    IsLeast (quotients P a m) (margin m δ a) := by
  constructor
  · rcases le_total (a-δ) (a*rate m) with z|z
    · rw [margin,min_eq_left z];exact empty_rate P a hm
    rw [margin,min_eq_right z];exact wave_rate P a hm
  rintro _ ⟨u,r,p,rfl⟩
  exact (le_div_iff₀ p).mpr (lower_gap P s k hm d h u r)

end ClockNetwork.Selection
