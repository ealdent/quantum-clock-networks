import Formal.ClockOffsetPrecision

/-!
Translate the strict physical crossover into the
largest admissible number of ticks. A ratio that is
itself an integer requires no off-by-one correction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

def capacity (q : Profile) (a δ : ℝ) := ⌈a*q.level / δ⌉₊

variable (q : Profile) (a δ : ℝ)
theorem room (d : ℕ) (hd : 2 ≤ d) (h : 0 < δ) :
    critical d δ q < a ↔ d ≤ capacity q a δ := by
  rw [critical,div_lt_iff₀ q.positive,← lt_div_iff₀ h,← Nat.lt_ceil,capacity]
  omega

variable {n r : ℕ} [NeZero n] [NeZero r] [Fact (2 < n)] (e : (n:ZMod r) ≠ 0)
variable (φ ψ : Source d) (h : weight φ = 1) (k : weight ψ = 1)
include h k

theorem fits_bank (hd : 2 ≤ d) (ha : 0 ≤ a) :
    unique_target (standing e) φ ψ a ↔ d ≤ capacity q a (spacing n) :=
  (physical φ ψ a h k hd ha q e).trans (room q a _ d hd spacing_pos)

omit h k in
theorem six_capacity [Fact (2 < 6)] :
    capacity q 1 (spacing 6) = 6 := by
  have p := (room q 1 (spacing 6) 6 (by decide) spacing_pos).mp
    (show critical 6 (spacing 6) q < 1 by linarith [(six_critical q).2])
  have b : ¬ critical 7 (spacing 6) q < 1 := by
    rw [critical,div_lt_iff₀ q.positive]
    norm_num
    linarith [(pin_interval q).2,six_rate.1]
  have g := mt (room q 1 _ 7 (by decide) spacing_pos).mpr b
  omega

local instance : Fact (2 < 6) := ⟨by decide⟩
theorem six_cutoff (hd : 2 ≤ d) :
    unique_target sixBanks φ ψ 1 ↔ d ≤ 6 := by
  obtain ⟨t⟩ := profile_exists
  have g := fits_bank t 1 (n:=6) (r:=4) (by decide) φ ψ h k hd zero_le_one
  rw [six_capacity] at g
  exact g

end ClockNetwork.Offset
