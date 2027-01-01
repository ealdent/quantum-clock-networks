import ModularTime.AreaTickTaper

/-! Necessity for every lag outside the allowed interval. The bound applies to any
decision whose observed Gram products obey the given affinity bound. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Ticks
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Matrix
open Marks (firstMark laterMark average)
open scoped ComplexOrder MatrixOrder
variable {m q n : ℕ} {E T : Type*} [Fintype T] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {w : T × Fin (m+1) → Fin m → E}

def risk (q : ℕ) (w : T × Fin (m+1) → Fin m → E) (i : Fin m) :=
  ∑ d, if d.2.val ≤ i.val ∧ i.val < d.2.val+q then 0 else ‖w d i‖^2

omit [InnerProductSpace ℂ E] in
theorem risk_nonneg (q : ℕ) (w : T × Fin (m+1) → Fin m → E) (i : Fin m) :
    0 ≤ risk q w i := by
  apply sum_nonneg
  intro d _
  split_ifs <;> positivity

theorem distant_pair (hw : ∀ i, ∑ d, ‖w d i‖^2 = 1)
    {i j : Fin m} (hq : 0 < q) (h : i.val+q ≤ j.val) :
    (∑ d, ‖⟪w d i,w d j⟫_ℂ‖) ≤ √(risk q w i)+√(risk q w j) := by
  let vote (d : T × Fin (m+1)) :=
    if d.2.val ≤ i.val ∧ i.val < d.2.val+q then i else j
  apply (Marks.pair_error vote w hw (show i ≠ j by omega)).trans
  apply add_le_add <;> apply sqrt_le_sqrt <;> apply sum_le_sum <;> intro d _
  · unfold vote
    split_ifs <;> first | omega | exact sq_nonneg _ | exact le_rfl
  unfold vote
  split_ifs <;> first | omega | exact sq_nonneg _ | exact le_rfl

theorem observation {i j : Fin m} {a : ℝ} {f : T → ℂ}
    (hw : ∀ i, ∑ d, ‖w d i‖^2 = 1) (hq : 0 < q) (h : i.val+q ≤ j.val)
    (ho : ∀ t, a*‖f t‖ ≤ ‖∑ y : Fin (m+1), ⟪w (t,y) i,w (t,y) j⟫_ℂ‖) :
    a*(∑ t, ‖f t‖) ≤ √(risk q w i)+√(risk q w j) := by
  refine le_trans ?_ (distant_pair hw hq h)
  rw [Fintype.sum_prod_type,mul_sum]
  exact sum_le_sum fun t _ => (ho t).trans (norm_sum_le _ _)

theorem distant_lag {S : Type*} [Fintype S] [NeZero m]
    {R : T → S → Matrix (Fin m) (Fin m) ℂ} {θ : T → S → ℝ} {b : T → ℝ} {a : ℝ}
    (hq : 0 < q) (hn : q ≤ n)
    (hb : ∀ l s, Marks.allowed (b l) (θ l s)) (hr : ∀ l s, (R l s).PosSemidef)
    (ha : 0 < a) (hw : ∀ i, ∑ d, ‖w d i‖^2 = 1)
    (ho : ∀ i l, a*‖Marks.finalEntry R θ n (firstMark m n i) (laterMark m n i) l‖ ≤
      ‖∑ y : Fin (m+1), ⟪w (l,y) (firstMark m n i),w (l,y) (laterMark m n i)⟫_ℂ‖) :
    average m (fun i => ‖Marks.initial R (firstMark m n i) (laterMark m n i)‖) ≤
      2/a * √(average m (risk q w)) + n/4 * average m (Marks.cost R b θ) := by
  have hh (i : Fin (m-n)) : (firstMark m n i).val+q ≤ (laterMark m n i).val :=
    Nat.add_le_add_left hn i.val
  simpa only [Fintype.card_fin] using Marks.mean_obstruction
    (Marks.firstMark_injective m n) (Marks.laterMark_injective m n)
    (risk_nonneg q w) (Marks.cost_positive hb hr) (Nat.cast_nonneg n) ha
    (fun i => Marks.entry_cost hb hr (Nat.cast_nonneg n) (firstMark m n i) (laterMark m n i))
    (fun i => observation hw hq (hh i) (ho i))

end ModularTime.Gowdy.HistoryReader.Ticks
