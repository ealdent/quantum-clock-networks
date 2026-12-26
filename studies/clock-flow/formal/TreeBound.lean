import ClockFlow.Adaptive

/-! Spread the precision budget over all leaves at the next stage.
This is a total amplitude estimate, with no division by the
probability of an individual observed history. -/
noncomputable section
namespace ClockFlow.Control
open Set Filter Topology
variable {G ζ : Type*} {ι : ℕ → Type*} {n : ℕ}
    {A B : ∀ n, ι n → G → ζ → G} {L : ℕ → ℕ → Set (G → ζ → G)}
    {δ : ℕ → ℝ} {F : Set G} {x : G} {a : ℕ → ℕ}
variable [Fintype ζ] [MetricSpace G] {ε : ℝ}

structure Expense (q : G → G → ℝ) (A : ∀ n, ι n → G → ζ → G) : Prop where
  nn : ∀ x y, 0 ≤ q x y
  weak : ∀ x y, q x y ≤ dist x y
  tri : ∀ x y z, q x z ≤ q x y + q y z
  next : ∀ n i x y, (∑ z, q (A n i x z) (A n i y z) ^ 2) ≤ q x y ^ 2

def allowance (ζ : Type*) [Fintype ζ] (ε : ℝ) (n : ℕ) :=
  share ε n / Real.sqrt (Fintype.card (Leaf ζ (n+1)))

variable [Nonempty ζ] {q : G → G → ℝ}

theorem allowance_pos (ζ : Type*) [Fintype ζ] [Nonempty ζ]
    (e : 0 < ε) (n : ℕ) : 0 < allowance ζ ε n := by
  unfold allowance share
  have := Fintype.card_pos (α := Leaf ζ (n+1))
  positivity

theorem many (h : TreePlan L A B (allowance ζ ε) F a) (u : Expense q A)
    (e : 0 < ε) (p : ∀ n, Leaf ζ n → ι n) (j : x ∈ F) (n : ℕ) :
    total (fun d => q (walk B p x n d) (walk A p x n d)) ≤
      ∑ i ∈ Finset.range n, share ε i := by
  induction n with
  | zero =>
    have t := u.weak x x
    rw [dist_self] at t
    simp [walk,t.antisymm (u.nn _ _),total_zero]
  | succ n ih =>
    let y (d : Leaf ζ (n+1)) := A n (p n (Fin.tail d)) (walk B p x n (Fin.tail d)) (d 0)
    have r : total (fun d => q (y d) (walk A p x (n+1) d)) ≤
        total (fun d => q (walk B p x n d) (walk A p x n d)) := by
      apply Real.sqrt_le_sqrt
      rw [branches]
      refine Finset.sum_le_sum fun d _ => ?_
      simp only [walk_more,y,Fin.tail_cons,Fin.cons_zero]
      exact u.next _ _ _ _
    rw [Finset.sum_range_succ,add_comm _ (share ε n)]
    apply (total_tri (f := fun d => q (walk B p x (n+1) d) (walk A p x (n+1) d))
      (g := fun _ => allowance ζ ε n)
      (k := fun d => q (y d) (walk A p x (n+1) d)) (fun _ => u.nn _ _) ?_).trans
    · apply add_le_add _ (r.trans ih)
      have v : 0 < Real.sqrt (Fintype.card (Leaf ζ (n+1))) := by
        exact Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)
      rw [total_const (allowance_pos ζ e _).le,allowance,mul_div_cancel₀ _ v.ne']
    intro d
    apply (u.tri _ (y d) _).trans
    apply add_le_add _ le_rfl
    apply (u.weak _ _).trans
    rw [walk]
    exact (h.2.2 p x j n (Fin.tail d) (p n (Fin.tail d)) (d 0)).le

end ClockFlow.Control
