import ClockFlow.Menus

/-! Measure the state error and the high-energy derivative together.
The ideal gates are isometries for this intermediate norm, even on
vectors outside the code. -/
noncomputable section
namespace ClockFlow.Control
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {ι : ℕ → Type*} [∀ n, Finite (ι n)]
    {A B : ∀ n, ι n → G → G} {L : ℕ → ℕ → Set (G → G)}
    {δ : ℕ → ℝ} {F : Set G} {x : G}
variable {g : Graph G E} {Λ : ℝ} {a : ℕ → ℕ}

structure Band (g : Graph G E) (Λ : ℝ) where
  high : E →ₗ[ℂ] E
  bound : 0 ≤ Λ
  small : ∀ v, ‖high v‖ ≤ ‖v‖
  low : ∀ x, ‖g.rate x-high (g.rate x)‖ ≤ Λ*‖g.put x‖

namespace Band
variable (b : Band g Λ)

def err (x y : G) := ‖g.put (x-y)‖ + ‖b.high (g.rate (x-y))‖

theorem weak (x y : G) : b.err x y ≤ dist x y := by
  rw [dist_eq_norm,g.size,err]
  exact add_le_add le_rfl (b.small _)

theorem strong (x y : G) : ‖g.rate x-g.rate y‖ ≤ (1+Λ)*b.err x y := by
  rw [← map_sub,err]
  have j := norm_le_insert' (g.rate (x-y)) (b.high (g.rate (x-y)))
  nlinarith [b.low (x-y),norm_nonneg (g.put (x-y)),b.bound,
    norm_nonneg (b.high (g.rate (x-y)))]

theorem state (x y : G) : dist (g.put x) (g.put y) ≤ b.err x y := by
  rw [dist_eq_norm,← map_sub,err]
  exact le_add_of_nonneg_right (norm_nonneg _)

theorem triangle (x y z : G) : b.err x z ≤ b.err x y + b.err y z := by
  unfold err
  rw [show x-z=x-y+(y-z) by abel,map_add,map_add,map_add,add_add_add_comm
    ‖g.put (x-y)‖ _ ‖g.put (y-z)‖]
  exact add_le_add (norm_add_le _ _) (norm_add_le _ _)

def Safe (f : G → G) :=
  (∀ x y, dist (g.put (f x)) (g.put (f y)) ≤ dist (g.put x) (g.put y)) ∧
  ∀ x, b.high (g.rate (f x))=b.high (g.rate x)

theorem short {f : G → G} (h : b.Safe f) (x y : G) :
    b.err (f x) (f y) ≤ b.err x y := by
  have j := h.1 x y
  rw [dist_eq_norm,dist_eq_norm] at j
  simp only [err,map_sub,h.2]
  exact add_le_add j le_rfl

omit [∀ n, Finite (ι n)] in
theorem track (h : Plan L A B δ F a) (k : ∀ n i, b.Safe (A n i))
    (p : ∀ n, ι n) (j : x ∈ F) (n : ℕ) :
    b.err (run B p x n) (run A p x n) ≤ ∑ i ∈ Finset.range n, δ i := by
  induction n with
  | zero => simp [err,run]
  | succ n ih =>
    rw [run,run,Finset.sum_range_succ,add_comm]
    refine (b.triangle _ (A n (p n) (run B p x n)) _).trans ?_
    exact add_le_add ((b.weak _ _).trans (h.2.2 p x j n (p n)).le)
      ((b.short (k n (p n)) _ _).trans ih)

end Band
end ClockFlow.Control
