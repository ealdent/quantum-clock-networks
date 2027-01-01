import SplitRepeatVacuum
import SplitCost

/-! # Complete Wick contractions and orthogonality on the lattice -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

theorem word_gram (l m : List (Addr n Slot)) :
    Grid.gram ((Fock n).W l 1) ((Fock n).W m 1) =
      vacuum ((Fock n).W l * (Fock n).W m) := by
  rw [vact, Module.End.mul_apply, Fock, W.system, Wave.Frame.wick_symmetric]

private theorem leftover (l p m : List (Addr n Slot)) (hp : p ≠ []) :
    vacuum ((Fock n).expand (Fock n).C l p m) = 0 := by
  induction l generalizing p m with
  | nil =>
    cases p with
    | nil => exact (hp rfl).elim
    | cons a p => rw [Family.expand, List.cons_append, vact, Fock, W.system, Wave.Frame.vacuum]
  | cons a l ih =>
    rw [Family.expand, map_add, ih _ _ (List.cons_ne_nil _ _), zero_add]
    simp only [SplitWick.contract, slots_index, map_sum, map_smul, ih p _ hp, smul_zero,
      Finset.sum_const_zero]

/-- The chosen left slot must be paired with exactly one slot on the right.
The sum runs over occurrences, including equal labels. -/
theorem word_gram_step (a : Addr n Slot) (l m : List (Addr n Slot)) :
    Grid.gram ((Fock n).W (a::l) 1) ((Fock n).W m 1) =
      slots m (fun b r => (Fock n).C a b * Grid.gram ((Fock n).W l 1) ((Fock n).W r 1)) := by
  rw [word_gram, Family.product, Family.expand, map_add, leftover _ _ _ (List.cons_ne_nil _ _),
    zero_add]
  simp only [SplitWick.contract, slots_index, map_sum, map_smul, smul_eq_mul,
    word_gram, Family.product]

theorem word_gram_separate (l m : List (Addr n Slot)) (hl : l ≠ [])
    (hs : ∀ a ∈ l, ∀ b ∈ m, a.1 ≠ b.1) :
    Grid.gram ((Fock n).W l 1) ((Fock n).W m 1) = 0 := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a l =>
    rw [word_gram_step, ← slots_zero m]
    apply slots_congr
    intro b r hr
    have h := hs a List.mem_cons_self b (cut_info hr).1
    rw [Fock, W.system, Wave.Frame.family_C, Grid.C_other _ h, zero_mul]

private theorem cut_length {ι : Type} {m r : List ι} {b : ι} (h : (b,r) ∈ cuts m) :
    r.length + 1 = m.length := by
  obtain ⟨p,s,rfl,rfl⟩ := cut_iff.mp h
  rw [List.length_append, List.length_append, List.length_cons, add_assoc]

theorem word_gram_degree (l m : List (Addr n Slot)) (h : l.length ≠ m.length) :
    Grid.gram ((Fock n).W l 1) ((Fock n).W m 1) = 0 := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact (h rfl).elim
    | cons a m => rw [Family.W_nil, Module.End.one_apply, Fock, W.system, Wave.Frame.vacuum]
  | cons a l ih =>
    rw [word_gram_step, ← slots_zero m]
    apply slots_congr
    intro b r hr
    have k : l.length ≠ r.length := fun he =>
      h (by rw [List.length_cons, he, cut_length hr])
    rw [ih r k, mul_zero]

#print axioms word_gram
#print axioms word_gram_step
#print axioms word_gram_separate
#print axioms word_gram_degree

end ADM.Split.FlatPair
