import Formal.ClockDualToneFeedback

/-!
The adversary chooses the same origin x for both signs,
where the worst of the two angular discrepancies is smallest.
No offset selection can make these two inputs easier to tell
apart than the stated one-call affinity allows.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}
variable {n : ℕ}
variable {a b A B c D : ℝ} {z : ℝ}

def Achieves (r β ε : ℝ) (n : ℕ) :=
  ∃ F : Law Bool Bool, Tree n F ∧ ∀ t f, 1-ε ≤ F (data r β t f) f

theorem Reads.achieves (e : Reads r β ε n) : Achieves r β ε (4*n) := by
  obtain ⟨D,l⟩ := e
  exact ⟨_,calls D r n,l⟩

theorem blind (r β x : ℝ) (j : Bool) (s : ℝ) :
    cos (miss r β x) ≤ affinity (data r β x true j s) (data r β x false j s) := by
  have w : (phase r β j (x+s) + phase r β j (x+ -s))/2 = phase r β j x := by
    unfold phase
    ring
  apply le_trans _ (chance_lower (phase r β j (x+s)) (phase r β j (x+ -s)))
  rw [w]
  exact cos_le_cos_of_nonneg_of_le_pi (angle_range _).1
    ((miss_range ..).2.trans (half_le_self pi_pos.le)) (angle_phase ..)

theorem adaptive (a : Minimum r β δ) (d : ε ≤ 1/2) (e : Achieves r β ε n) :
    (cos δ ^ n)^2 ≤ 4*ε*(1-ε) := by
  obtain ⟨F,b,v⟩ := e
  obtain ⟨x,l⟩ := a.2
  have z : cos δ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨cos_nonneg_of_mem_Icc ⟨by linarith [a.range.1,pi_pos],a.range.2⟩,cos_le_one _⟩
  exact limit b (admissible r β x true) (admissible r β x false) z
    (fun j s => by rw [← l]; exact blind r β x j s) d (v x true) (v x false)

theorem exponential (x : ℝ) (d : 0 ≤ x) (g : x ≤ 1) :
    exp (-(x^2)) ≤ cos x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have b : x^2 ≤ 1 := by nlinarith
  have c := mul_le_mul (add_one_le_exp (x^2)) (one_sub_sq_div_two_le_cos (x:=x))
    (by linarith) (exp_pos _).le
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr b)]

end ClockNetwork.DualTone
