import Formal.ClockInterveneFiniteOutside

/-! A nonzero sum of k unit-modulus exponentials cannot vanish at k consecutive changes. A quantitative version allows errors and repeated frequencies. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Harmonics
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable {I : Type}

def signal (z c : I → ℂ) (s : Finset I) (n : ℕ) := ∑ i ∈ s, c i * (z i)^n

theorem remove (z c : I → ℂ) {i : I} {s : Finset I} (e : i ∉ s) (n : ℕ) :
    signal z c (insert i s) (n+1) - z i * signal z c (insert i s) n =
      signal z (fun j => c j * (z j - z i)) s n := by
  rw [signal,signal,signal,mul_sum,← sum_sub_distrib,sum_insert e]
  rw [show c i * z i ^ (n+1) - z i * (c i * z i ^ n) = 0 by ring,zero_add]
  exact sum_congr rfl fun _ _ => by ring

theorem stability (z : I → ℂ) (u : ∀ i, ‖z i‖ = 1) (s : Finset I) (c : I → ℂ)
    {r : ℝ} (a : 0 ≤ r) (h : ∀ n, n < s.card → ‖signal z c s (n+1)‖ ≤ r) :
    ‖signal z c s 0‖ ≤ ((2:ℝ)^s.card - 1)*r := by
  induction s using Finset.induction_on generalizing c r with
  | empty => simp [signal]
  | @insert i s e g =>
    rw [card_insert_of_notMem e] at h ⊢
    let f := signal z c (insert i s)
    let b := fun j => c j*(z j-z i)
    have w (n : ℕ) : f (n+1) - z i * f n = signal z b s n := remove _ _ e _
    have x : ∀ n, n < s.card → ‖signal z b s (n+1)‖ ≤ 2*r := by
      intro n k
      rw [← w,two_mul]
      apply (norm_sub_le _ _).trans
      rw [norm_mul,u,one_mul]
      exact add_le_add (h (n+1) (by omega)) (h n (by omega))
    have q := g b (by positivity) x
    have l : f 0 * z i = f 1 - signal z b s 0 := by rw [← w]; ring
    calc
      _ = ‖f 0 * z i‖ := by rw [norm_mul,u,mul_one]
      _ ≤ r + ((2:ℝ)^s.card - 1)*(2*r) := by
        rw [l]
        exact (norm_sub_le _ _).trans (add_le_add (h 0 (by omega)) q)
      _ = _ := by ring

theorem tail_bound (z c : I → ℂ) (u : ∀ i, ‖z i‖ = 1)
    (s : Finset I) (l : ℕ) (k : s.card ≤ l) :
    ‖signal z c s 0‖^2 ≤ ((2:ℝ)^s.card - 1)^2 *
      ∑ n ∈ range l, ‖signal z c s (n+1)‖^2 := by
  let R := ∑ n ∈ range l, ‖signal z c s (n+1)‖^2
  have a : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  have f (n : ℕ) (e : n < s.card) : ‖signal z c s (n+1)‖ ≤ Real.sqrt R :=
    Real.le_sqrt_of_sq_le ((single_le_sum (f := fun n => ‖signal z c s (n+1)‖^2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr (e.trans_le k))))
  have g := pow_le_pow_left₀ (norm_nonneg _) (stability z u s c (Real.sqrt_nonneg R) f) 2
  rw [mul_pow,Real.sq_sqrt a] at g
  exact g
end Harmonics
end Decision

end ClockNetwork.Intervene.Visibility
