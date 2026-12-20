import Formal.ClockWindowCertRestriction

/-!
Soundness of an arbitrary finite tree of midpoint subdivisions.
A leaf needs every scaled coefficient strictly positive.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

inductive Verified (n : ℕ) : (ℕ → ℝ) → Prop
  | leaf (a : ℕ → ℝ) : (∀ i ≤ n, 0 < a i) → Verified n a
  | split (a : ℕ → ℝ) : Verified n (firstHalf n a) → Verified n (secondHalf n a) →
      Verified n a

theorem Verified.sound {n : ℕ} {a : ℕ → ℝ} (v : Verified n a)
    {t : ℝ} (h : t ∈ Set.Icc 0 1) : 0 < bern n a t := by
  induction v generalizing t with
  | leaf _ p => exact bern_pos p h
  | split a _ _ l r =>
    rcases le_total t (1/2) with d|d
    · have p := l (t:=2*t) ⟨by linarith [h.1],by linarith⟩
      rw [first_value,show 2*t/2=t by ring] at p
      exact pos_of_mul_pos_right p (by positivity)
    have p := r (t:=2*t-1) ⟨by linarith,by linarith [h.2]⟩
    rw [second_value,show (1+(2*t-1))/2=t by ring] at p
    exact pos_of_mul_pos_right p (by positivity)

def eval (n : ℕ) (a : ℕ → ℝ) (t : ℝ) := ∑ k ∈ range (n+1), a k * t^k

theorem certified {n : ℕ} {a : ℕ → ℝ} (v : Verified n (convertPower n a))
    {t : ℝ} (h : t ∈ Set.Icc 0 1) : 0 < eval n a t := by
  have p := v.sound h
  rw [convert_exact] at p
  exact pos_of_mul_pos_right p (by positivity)

end ClockNetwork.WindowCert
