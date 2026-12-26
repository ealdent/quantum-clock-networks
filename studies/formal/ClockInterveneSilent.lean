import Formal.ClockInterveneResponseModes
import Formal.ClockInterveneLadder

/-! Lower bounds on the size and exact phase pattern of any stationary bypass. Small erroneous counts are permitted in the size test. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Harmonics
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable {I : Type} [Fintype I]
variable (H K : A → ℝ) (E : B → ℝ) (t : ℝ)
variable [Fintype A] [Fintype B] {r F : Table (A × B)}

theorem quiet (s : State r) (h : Invariant (sumLaw (fun x => H x + K x) E) r)
    (p : Positive F) {l : ℕ} (k : Fintype.card B ≤ l) :
    chance H K t r F 0 ≤ ((2:ℝ)^l - 1)^2 * ∑ n ∈ range l, chance H K t r F (n+1) := by
  obtain ⟨U,b,c,g⟩ := expansion H K E t s h p
  simp only [g]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e : (univ : Finset B).card ≤ l := by simpa using k
  apply (tail_bound _ _ (tone_norm E t) _ l e).trans
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  have a : (1:ℝ) ≤ 2 := by norm_num
  exact pow_le_pow_left₀ (sub_nonneg.mpr (one_le_pow₀ a))
    (sub_le_sub (pow_le_pow_right₀ a e) le_rfl) _

theorem size (s : State r) (h : Invariant (sumLaw (fun x => H x + K x) E) r)
    (p : Positive F) (e : 0 < chance H K t r F 0)
    (z : ∀ n, 0 < n → n < m → chance H K t r F n = 0) :
    m ≤ Fintype.card B := by
  by_contra a
  have u := quiet H K E t s h p (l := m-1) (by omega)
  rw [sum_eq_zero (fun i v => z (i+1) (by omega) (by have := mem_range.mp v; omega)),mul_zero] at u
  exact (not_le.mpr e) u

def contains (m : ℕ) := ∃ v : ℂ, ∀ i : Fin m, ∃ b, tone E t b = Ladder.mode m i.val * v

theorem root_power [NeZero m] (i : Fin m) (n : ℕ) (h : m ∣ n) :
    Ladder.mode m i.val ^ n = 1 := by
  obtain ⟨l,rfl⟩ := h
  rw [pow_mul,Ladder.cycles,one_pow]

theorem phase_set [NeZero m] (s : State r) (h : Invariant (sumLaw (fun x => H x + K x) E) r)
    (p : Positive F) (e : 0 < chance H K t r F 0)
    (z : ∀ n, n < 2*Fintype.card B → ¬m ∣ n → chance H K t r F n = 0) :
    contains E t m := by
  obtain ⟨U,b,c,g⟩ := expansion H K E t s h p
  have a : ∃ u, signal (tone E t) (c u) univ 0 ≠ 0 := by
    by_contra! d
    simp [g,d] at e
  obtain ⟨u,d⟩ := a
  obtain ⟨v,f⟩ := profile d
  refine ⟨v,fun i => rotation_closed _ _ f (r := Ladder.mode m i.val) (exp_ne_zero _) ?_⟩
  intro n y
  by_cases j : m ∣ n
  · rw [root_power i n j,one_mul]
  have l := z n y j
  rw [g] at l
  have k := (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg
    ‖signal (tone E t) (c x) univ n‖)).mp l u (mem_univ _)
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp k),mul_zero]
end Harmonics
end Decision

end ClockNetwork.Intervene.Visibility
