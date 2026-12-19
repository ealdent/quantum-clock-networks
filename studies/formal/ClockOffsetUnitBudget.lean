import Formal.ClockOffsetConvention

/-!
At norm one the six-site example allows precisely two ticks
if the energy origin is free. Fixing the unshifted law
at norm at most one excludes every nontrivial clock.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

local instance : Fact (2 < 6) := ⟨by decide⟩

theorem unit_caps (q : Profile) (p : Top) :
    capacity q (1/p.level) (spacing 6) = 1 ∧
    capacity q (2/p.level) (spacing 6) = 2 := by
  have r : 0 < p.level := by linarith [p.low]
  have u : q.level < spacing 6*p.level := by
    have z := mul_le_mul six_rate.1 p.low (by norm_num) spacing_pos.le
    linarith only [z,(pin_interval q).2]
  have v : spacing 6*p.level < 2*q.level := by
    have z := mul_le_mul six_rate.2 p.high r.le (by norm_num)
    linarith only [z,(pin_interval q).1]
  have s : 0 < spacing 6 := spacing_pos
  have h : 0 < q.level := q.positive
  have e (i : ℝ) (j : ℕ) :
      j < capacity q (i/p.level) (spacing 6) ↔ j*(spacing 6*p.level) < i*q.level := by
    rw [capacity,Nat.lt_ceil,lt_div_iff₀ s,div_mul_eq_mul_div,lt_div_iff₀ r,mul_assoc]
  have a := (e 1 0).mpr (by simpa)
  have b := mt (e 1 1).mp (by norm_num;exact u.le)
  have c := (e 2 1).mpr (by simpa)
  have g := mt (e 2 2).mp (by norm_num;linarith only [u])
  omega

variable (φ ψ : Source d) (h : weight φ = 1) (k : weight ψ = 1) (hd : 2 ≤ d)
include h k hd

theorem six_centered : afforded _ _ sixBanks φ ψ 1 ↔ d = 2 := by
  obtain ⟨q⟩ := profile_exists
  obtain ⟨p⟩ := top_exists
  have t := under_budget φ ψ p h k hd 6 4 (by decide) q (show (0:ℝ) ≤ 1 from zero_le_one)
  rw [mul_one,(unit_caps q p).2] at t
  exact t.trans (by omega)

set_option synthInstance.maxSize 1024 in
theorem six_unshifted {a : ℝ} (ha : 0 ≤ a)
    (r : Witness.BoundedBy ((a:ℂ) • law (left sixBanks d) (right sixBanks d) φ ψ) 1) :
    ¬ unique_target sixBanks φ ψ a := by
  obtain ⟨q⟩ := profile_exists
  obtain ⟨p⟩ := top_exists
  have z : a*p.level ≤ 1 := (calibration _ _ φ ψ p h k hd ha).2
    ⟨zero_le_one,by simpa using r⟩
  intro g
  have t := (physical φ ψ a h k hd ha q (n:=6) (r:=4) (by decide)).mp g
  have l : 0 < p.level := by linarith [p.low]
  have y := (room q (1/p.level) (spacing 6) d hd spacing_pos).mp
    (lt_of_lt_of_le t ((le_div_iff₀ l).mpr z))
  rw [(unit_caps q p).1] at y
  omega

end ClockNetwork.Offset
