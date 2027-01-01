import SplitEnergyGrid
import SplitRepeatSymbol

/-! # The classical bracket with a normal has zero constant part -/
noncomputable section
namespace ADM.Split.W
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
variable {κ : Type} {n : ℕ}

private def order (x : Site n) (m : ℕ) (e : Form κ) :=
  Fits x (fun l => m ≤ l.length) e

private theorem prod_order {x : Site n} {m r : ℕ} {a b : Form κ}
    (ha : order x m a) (hb : order x r b) : order x (m+r) (.mul a b) :=
  Fits.mul ha hb (fun l t hl ht => by rw [List.length_append]; exact Nat.add_le_add hl ht)

private theorem order_left {x : Site n} {m : ℕ} {a : Form κ}
    (ha : order x m a) (b : Form κ) : order x m (.mul a b) :=
  prod_order ha (show order x 0 b from fun _ _ _ => Nat.zero_le _)

private theorem normal_order (x : Site n) (f : R) : order x 2 (normal f) := by
  have pos (i j : I) : order x 1 (q i j) :=
    fit_sym x (fun _ => Fits.field (by simp)) i j
  have minor (a b c d : I) :
      order x 2 (.sub (.mul (q a b) (q c d)) (.mul (q a d) (q c b))) :=
    Fits.sub (prod_order (pos _ _) (pos _ _)) (prod_order (pos _ _) (pos _ _))
  have cof (i j : I) : order x 2 (cofE i j) := by
    fin_cases i <;> fin_cases j <;>
      exact Fits.sub (prod_order (pos _ _) (pos _ _)) (prod_order (pos _ _) (pos _ _))
  have det : order x 2 deltaE := by
    have term (i j a b c d : I) :
        order x 2 (.mul (q i j) (.sub (.mul (q a b) (q c d)) (.mul (q a d) (q c b)))) :=
      prod_order (show order x 0 (q i j) from fun _ _ _ => Nat.zero_le _) (minor a b c d)
    exact Fits.add (Fits.sub (term _ _ _ _ _ _) (term _ _ _ _ _ _)) (term _ _ _ _ _ _)
  have kin : order x 2 kinetic := order_left (order_left det _) _
  have pot : order x 2 potential :=
    Fits.sub (Fits.zero _ _) (Fits.total fun i => Fits.total fun j => order_left (cof i j) _)
  exact Fits.coeff_left _ (Fits.add kin pot)

theorem normal_words (n : ℕ) (f : R) : (grid n (normal f)).On (fun l => 2 ≤ l.length) :=
  Block.On.scale _ (Block.on_collect _ fun x _ => normal_order x f)

theorem outer_words {ι : Type} {P : Block ι} (h : P.On fun l => 2 ≤ l.length)
    (σ : ι → ι → ℝ) (Q : Block ι) : (bracket σ P Q).On (fun l => l ≠ []) := by
  apply Block.on_collect
  intro i hi
  apply Block.on_collect
  intro j _
  by_cases hc : P.c i = 0
  · intro z _ hz
    exact (hz (by simp [Block.scale,hc])).elim
  apply Block.On.scale
  apply on_per
  intro a r hr
  apply on_per
  intro b s _
  apply Block.on_atom
  obtain ⟨p,t,he,hg⟩ := cut_iff.mp hr
  have hh := h i hi hc
  intro hz
  rw [he,List.length_append,List.length_cons] at hh
  have hl := congrArg List.length hz
  rw [hg,List.length_append,List.length_append,List.length_nil] at hl
  omega

variable [DecidableEq κ]

theorem wick_vacuum (P : Chart n κ) (h : P.On (fun l => l ≠ [])) :
    Grid.gram 1 (P.wick (system n κ) 1) = 0 := by
  rw [Block.wick,Wave.gram_sum]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hc : P.c i = 0
  · simp [hc]
  cases he : P.w i with
  | nil => exact (h i hi hc he).elim
  | cons a l =>
    rw [system,Wave.Frame.vacuum,mul_zero]

/-- The inner tree can be arbitrary. This statement concerns its lattice Poisson model. -/
theorem normal_model_vacuum (n : ℕ) (f : R) (t : SplitLimit.Tree Slot) :
    Grid.gram 1 ((model n (.fork (.leaf (normal f)) t)).wick (system n Slot) 1) = 0 :=
  wick_vacuum _ (outer_words (normal_words n f) _ _)

variable [Fintype κ]
theorem model_action (t : SplitLimit.Tree κ) (j : ℕ) :
    (model (index j) t).wick (system (index j) κ) = action t.expansion j := by
  apply Repeat.wick_ext
  intro x
  rw [classical,eval_grid,Tree.grid_expansion]

theorem normal_target_vacuum (f : R) (t : SplitLimit.Tree Slot) (j : ℕ) :
    Grid.gram 1 (action (SplitLimit.Tree.fork (.leaf (normal f)) t).expansion j 1) = 0 := by
  rw [←model_action]
  exact normal_model_vacuum _ _ _

theorem normal_form_vacuum (f : R) (t : SplitLimit.Tree Slot) :
    form (SplitLimit.Tree.fork (.leaf (normal f)) t).expansion 1 1 = 0 := by
  apply tendsto_nhds_unique (converges _ 1 1)
  simp only [normal_target_vacuum]
  exact tendsto_const_nhds

#print axioms normal_words
#print axioms outer_words
#print axioms wick_vacuum
#print axioms normal_model_vacuum
#print axioms model_action
#print axioms normal_target_vacuum
#print axioms normal_form_vacuum
end ADM.Split.W
