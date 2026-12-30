import ModularTime.Midpoint

/-! Robustness without any spectral assumptions. The averages can be
translated because the orbit is isometric and the target is stationary.
The constants do not depend on the number of energy levels. -/
namespace ModularTime.Grids
open Finset
variable {V : Type*} [NormedAddCommGroup V]

theorem flatten (x : ℕ → V) (h n : ℕ) :
    (∑ i ∈ range (n*h), x i) = ∑ j ∈ range h, ∑ i ∈ range n, x (i*h+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp_rw [show ∀ j, (∑ i ∈ range (n+1), x (i*h+j)) =
      (∑ i ∈ range n, x (i*h+j)) + x (n*h+j) from fun _ => sum_range_succ _ _]
    rw [sum_add_distrib]

def GridError (x : ℕ → V) (h n : ℕ) (ε : ℝ) : Prop :=
  ∀ j : ℕ, ‖∑ i ∈ range n, x (i*h+j)‖ ≤ (n:ℝ) * ε

theorem block_bound {x : ℕ → V} {h n : ℕ} {ε : ℝ} (u : GridError x h n ε)
    (j : ℕ) : ‖∑ i ∈ range (n*h), x (i+j)‖ ≤ (↑(n*h) : ℝ) * ε := by
  rw [flatten (fun i => x (i+j)) h n]
  refine (norm_sum_le _ _).trans ?_
  have a := sum_le_card_nsmul (range h)
    (fun k => ‖∑ i ∈ range n, x (i*h+k+j)‖) (n*ε) (fun k _ => by
      simpa only [add_assoc] using u (k+j))
  rw [card_range, nsmul_eq_mul] at a
  push_cast
  exact a.trans (le_of_eq (by ring))

theorem repeated {x : ℕ → V} {h n : ℕ} {ε : ℝ} (u : GridError x h n ε)
    (m : ℕ) : ‖∑ i ∈ range (m*(n*h)), x i‖ ≤ (↑(m*(n*h)) : ℝ) * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add]
    refine (norm_add_le _ _).trans ?_
    have v := block_bound u (m*(n*h))
    simp_rw [add_comm _ (m*(n*h))] at v
    exact (add_le_add ih v).trans (le_of_eq (by push_cast; ring))

theorem bezout {x : ℕ → V} {h n k m q r : ℕ} {ε δ : ℝ}
    (u : GridError x h n ε) (v : GridError x k m δ)
    (step : q*(n*h) = r*(m*k)+1) (iso : ∀ i, ‖x i‖ = ‖x 0‖) :
    ‖x 0‖ ≤ (↑(q*(n*h)):ℝ) * ε + (↑(r*(m*k)):ℝ) * δ := by
  have a := repeated u q
  rw [step] at a ⊢
  have b := (norm_sub_le _ _).trans (add_le_add a (repeated v r))
  rwa [sum_range_succ_sub_sum, iso] at b

theorem adjacent {x : ℕ → V} {n : ℕ} {ε δ : ℝ} (hn : 1 ≤ n)
    (u : GridError x n n ε) (v : GridError x (n-1) (n+1) δ)
    (iso : ∀ i, ‖x i‖ = ‖x 0‖) :
    ‖x 0‖ ≤ (n:ℝ)^2 * ε + ((n:ℝ)^2-1) * δ := by
  have step : 1*(n*n) = 1*((n+1)*(n-1))+1 := by
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le hn
    rw [h, Nat.add_sub_cancel_left]
    ring
  have h := bezout u v step iso
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_one, one_mul, one_mul, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Nat.cast_sub hn, Nat.cast_one] at h
  exact h.trans (le_of_eq (by ring))

end ModularTime.Grids
