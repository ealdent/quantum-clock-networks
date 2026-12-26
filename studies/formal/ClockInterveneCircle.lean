import Formal.ClockInterveneShift

/-! All private settings are implemented by a single phase increment and its integer multiples. The selected coherence takes a full turn in m common increments. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {m : ℕ}

theorem short_turn {x : ℝ} (a : 0 < x) (b : x < 4) : Pulse.wave x ≠ 1 := by
  intro z
  have p := Real.pi_pos
  have i : 0 < (Pulse.wave (x/2)).im := by
    rw [Pulse.wave,show (Real.pi / 2 : ℂ) * I * ↑(x/2:ℝ) =
        ↑(Real.pi * x / 4) * I by push_cast; ring,exp_ofReal_mul_I_im]
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    nlinarith
  have k := Pulse.wave_add (x/2) (x/2)
  rw [show x/2+x/2 = x by ring,z] at k
  rcases mul_self_eq_one_iff.mp k.symm with h|h <;> simp [h] at i

def step (m : ℕ) (Δ : ℝ) := 4 / ((m : ℝ) * Δ)

theorem distinct_phase {Δ : ℝ} (h : Δ ≠ 0) {q w : Question m}
    (d : difference q = difference w) (u : q ≠ w) :
    Pulse.wave (amount (step m Δ) q w * Δ) ≠ 1 := by
  have n : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt q.1.isLt
  have k (x y : Question m) (t : x.1.val < y.1.val) :
      Pulse.wave (amount (step m Δ) y x * Δ) ≠ 1 := by
    have v : (x.1.val : ℝ) < y.1.val := by exact_mod_cast t
    have z : (y.1.val : ℝ) < m := by exact_mod_cast y.1.isLt
    have e : amount (step m Δ) y x * Δ = 4 * ((y.1.val : ℝ) - x.1.val) / m := by
      unfold amount step
      field_simp
    rw [e]
    exact short_turn (div_pos (mul_pos (by norm_num) (sub_pos.mpr v)) n)
      ((div_lt_iff₀ n).mpr (by linarith [Nat.cast_nonneg (α := ℝ) x.1.val]))
  rcases (first_ne d u).lt_or_gt with a|a
  · intro z
    apply k q w a
    rw [← mul_one (Pulse.wave _),← z,← Pulse.wave_add]
    rw [show amount (step m Δ) w q * Δ + amount (step m Δ) q w * Δ = 0 by
      unfold amount; ring]
    rw [z]
    simp [Pulse.wave]
  exact k w q a

variable (J : Laws A B C D)

def readout (ρ : Table (A × B)) (τ : Table (C × D)) (t : ℝ) (q : Question m) :=
  arrange (tensor (drive (J.h ∘ Prod.fst) (J.k ∘ Prod.snd) t q ρ) τ)

theorem normalized [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {ρ : Table (A × B)} {τ : Table (C × D)} (s : State ρ) (u : State τ)
    (t : ℝ) (q : Question m) : State (readout J ρ τ t q) :=
  arrange_state (tensor_state (valid_drive s _ _ _ _) u)

def gap (x y : Lab A B C D) := J.clocks (order x).1 - J.clocks (order y).1

theorem different {ρ : Table (A × B)} {τ : Table (C × D)}
    {x y : Lab A B C D} (h : J.transition ρ τ x y) {q w : Question m}
    (d : difference q = difference w) (v : q ≠ w) :
    let t := step m (gap J x y)
    readout J ρ τ t q x y ≠ readout J ρ τ t w x y := by
  intro t
  have c : gap J x y ≠ 0 := sub_ne_zero.mpr h.2.1
  have a := distinct_phase c d v
  simp only [readout,arrange,tensor,withProgram]
  rw [multiplier _ _ t d]
  intro b
  have e := mul_right_cancel₀ h.2.2.2 b
  have k : drive (J.h ∘ Prod.fst) (J.k ∘ Prod.snd) t w ρ (order x).1 (order y).1 ≠ 0 := by
    rw [driven]
    exact mul_ne_zero (exp_ne_zero _) h.2.2.1
  exact a (mul_right_cancel₀ k (e.trans (one_mul _).symm))
end Decision

end ClockNetwork.Intervene.Visibility
