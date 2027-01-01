import ClockFlow.Kraus

/-! Bounds on the full classical output distribution, and on the
root-mean-square energy including unsuccessful outcomes. -/
noncomputable section
namespace ClockFlow.Control
open Set Filter Topology
variable {G ζ : Type*} {ι : ℕ → Type*} {n : ℕ}
    {A B : ∀ n, ι n → G → ζ → G} {L : ℕ → ℕ → Set (G → ζ → G)}
    {δ : ℕ → ℝ} {F : Set G} {x : G} {a : ℕ → ℕ}
variable [Fintype ζ] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {g : Graph G E} {Λ ε : ℝ}

variable {D : Type*} [Fintype D]

theorem probability (g : Graph G E) (h : ∀ n i y,
    (∑ z, ‖g.put (B n i y z)‖^2) = ‖g.put y‖^2)
    (p : ∀ n, Leaf ζ n → ι n) (x : G) (n : ℕ) :
    total (fun d => ‖g.put (walk B p x n d)‖) = ‖g.put x‖ := by
  rw [← sq_eq_sq₀ (total_nn _) (norm_nonneg _),total_sq]
  induction n with
  | zero => simp [walk,Finset.sum_const]
  | succ n ih =>
    rw [branches]
    simpa only [walk_more,h] using ih

def TV (g : Graph G E) (Y X : D → G) :=
  (∑ d, |‖g.put (Y d)‖^2-‖g.put (X d)‖^2|)/2

theorem variation (b : Band g Λ) (Y X : D → G) (p : total (fun d => ‖g.put (Y d)‖) = 1)
    (q : total (fun d => ‖g.put (X d)‖) = 1) :
    TV g Y X ≤ total (fun d => b.err (Y d) (X d)) := by
  let r := fun d => b.err (Y d) (X d)
  let f := fun d => ‖g.put (Y d)‖+‖g.put (X d)‖
  have u : total f ≤ 1+1 := by
    rw [← p]
    exact (total_tri (f := f) (g := fun d => ‖g.put (Y d)‖) (k := fun d => ‖g.put (X d)‖)
      (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun _ => le_rfl)).trans
        (add_le_add le_rfl (by rw [q,p]))
  rw [TV,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (cs r f |>.trans
    (mul_le_mul_of_nonneg_left (show total f ≤ 2 by linarith) (total_nn r)))
  refine Finset.sum_le_sum (fun d _ => ?_)
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ f d from add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [mul_comm (f d)]
  have l := b.state (Y d) (X d)
  rw [dist_eq_norm] at l
  exact mul_le_mul_of_nonneg_right ((abs_norm_sub_norm_le (g.put (Y d)) (g.put (X d))).trans l)
    (show 0 ≤ f d from add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem energy (b : Band g Λ) (Y X : D → G)
    (q : total (fun d => ‖g.rate (X d)‖) ≤ Λ) :
    total (fun d => ‖g.rate (Y d)‖) ≤ Λ+(1+Λ)*total (fun d => b.err (Y d) (X d)) := by
  rw [← total_mul (by linarith [b.bound] : 0 ≤ 1+Λ)]
  apply le_trans _ (add_le_add q le_rfl)
  apply total_tri (fun _ => norm_nonneg _)
  intro d
  exact (norm_le_insert' _ _).trans (add_le_add le_rfl (b.strong _ _))

end ClockFlow.Control
