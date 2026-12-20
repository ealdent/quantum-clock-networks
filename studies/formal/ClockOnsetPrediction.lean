import Formal.ClockOnsetProducts

/-!
The last k errors alone give the next-step bound 2^k - 1.
A larger certified support bound also works, including when
several of the frequencies happen to coincide.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

variable {Λ Δ : Finset ℝ} {p q : ℝ → ℝ}

theorem point_add (T h : ℝ) (i j : ℕ) :
    point (point T h i) h j = point T h (i+j) := by
  unfold point
  push_cast
  ring

theorem Limited.grid (a : Limited Λ p) (T h : ℝ) {ε : ℝ}
    (b : ∀ m < Λ.card, |p (point T h m)| ≤ ε) (n : ℕ) :
    |p (point T h n)| ≤ gain Λ.card n * ε := by
  obtain ⟨c,g⟩ := a
  have r (t : ℝ) : |p t| = ‖signal Λ id c t‖ := by
    rw [← g,Complex.norm_real,Real.norm_eq_abs]
  rw [r]
  exact samples Λ id c T h (fun m j => (r _).symm.trans_le (b m j)) _

theorem Limited.prediction (a : Limited Λ p) {k : ℕ} (j : Λ.card ≤ k)
    (T h : ℝ) {ε : ℝ} (e : 0 ≤ ε)
    (b : ∀ m < k, |p (point T h m)| ≤ ε) :
    |p (point T h k)| ≤ (2^k-1)*ε := by
  have r := a.grid (point T h (k-Λ.card)) h (ε:=ε) (fun m w => by
    rw [point_add]
    exact b _ (by omega)) Λ.card
  rw [point_add,Nat.sub_add_cancel j,next] at r
  have z := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) j
  exact r.trans (mul_le_mul_of_nonneg_right (by linarith) e)

theorem Limited.equal (a : Limited Λ p) (b : Limited Δ q) {x y : ℝ} (j : x < y)
    (d : ∀ s ∈ Set.Icc x y, p s = q s) : p = q := by
  have z : Limited (Λ ∪ Δ) _ := (a.le subset_union_left).sub (b.le subset_union_right)
  funext t
  apply sub_eq_zero.mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  exact Modes.unique z j (fun s v => by simp [d s v]) t

end ClockNetwork.Onset
