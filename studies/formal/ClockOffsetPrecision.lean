import Formal.ClockOffsetSixRate

/-!
Rigorous rational intervals for the physical six-site
frequency, the preparation gap, their ratio and the
energy margin at unit coupling.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

local instance : Fact (2 < 6) := ⟨by decide⟩

theorem increasing {x y : ℝ} (a : 0 ≤ x) (b : y < 1) (h : x < y) : cubic x < cubic y := by
  have p : 0 < y^2+x*y+x^2+8*(1-y)+8*(1-x) := by
    have := sub_pos.mpr b
    have := sub_pos.mpr (h.trans b)
    have : 0 < y := a.trans_lt h
    positivity
  have e := mul_pos (sub_pos.mpr h) p
  unfold cubic
  linarith only [e]

variable (q : Profile)
theorem pin_interval :
    133801737490977494/10^18 ≤ q.level ∧ q.level ≤ 133801737490977495/10^18 := by
  constructor
  · by_contra! h
    have e := increasing q.positive.le (by norm_num) h
    rw [q.equation] at e
    norm_num [cubic] at e
  by_contra! h
  have e := increasing (by norm_num) q.below h
  rw [q.equation] at e
  norm_num [cubic] at e

theorem six_critical :
    9103168767012991/10^16 ≤ critical 6 (spacing 6) q ∧
    critical 6 (spacing 6) q ≤ 9103168767012992/10^16 := by
  rw [critical,le_div_iff₀ q.positive,div_le_iff₀ q.positive]
  norm_num
  constructor <;> linarith [(pin_interval q).1,(pin_interval q).2,six_rate.1,six_rate.2]

def surplus (d : ℕ) (δ a : ℝ) := a*q.level-↑(d-1)*δ

theorem six_surplus :
    11999757720983739/10^18 ≤ surplus q 6 (spacing 6) 1 ∧
      surplus q 6 (spacing 6) 1 ≤ 11999757720983745/10^18 := by
  norm_num [surplus]
  constructor <;> linarith [(pin_interval q).1,(pin_interval q).2,six_rate.1,six_rate.2]

end ClockNetwork.Offset
