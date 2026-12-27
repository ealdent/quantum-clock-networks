import Formal.ClockSpectrumDeflation

/-!
Locate roots by exact signs at rational endpoints. A shared mesh
lets us compare roots of different factors by integer arithmetic.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def leftEnd (n : ℕ) := (n:ℝ)/10^15

structure Root (f : ℝ → ℝ) (n : ℕ) where
  value : ℝ
  low : leftEnd n ≤ value
  high : value ≤ leftEnd (n+1)
  zero : f value = 0

theorem left_strict : StrictMono leftEnd := by
  intro m n h
  unfold leftEnd
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

def locate (f : ℝ → ℝ) (n : ℕ) (h : Continuous f)
    (s : (f (leftEnd n) ≤ 0 ∧ 0 ≤ f (leftEnd (n+1))) ∨
      (f (leftEnd (n+1)) ≤ 0 ∧ 0 ≤ f (leftEnd n))) : Root f n := by
  apply Classical.choice
  have k := (left_strict (Nat.lt_succ_self n)).le
  have y : 0 ∈ f '' Set.Icc (leftEnd n) (leftEnd (n+1)) := by
    rcases s with a|a
    · exact intermediate_value_Icc k h.continuousOn a
    exact intermediate_value_Icc' k h.continuousOn a
  obtain ⟨t,⟨a,b⟩,g⟩ := y
  exact ⟨⟨t,a,b,g⟩⟩

theorem earlier {f g : ℝ → ℝ} {m n : ℕ} (u : Root f m) (v : Root g n) (a : m+1 < n) :
    u.value < v.value := u.high.trans_lt ((left_strict a).trans_le v.low)

end ClockNetwork.Spectrum
