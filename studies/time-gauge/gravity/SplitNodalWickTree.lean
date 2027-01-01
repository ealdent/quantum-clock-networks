import SplitNodalWickBase
import SplitProbe

/-! The single-contraction condition at the family actually used by a Lie tree. -/
noncomputable section
namespace ADM.Split.NodalWick
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {d : ℝ}

variable {t : SplitLimit.Tree Slot}

def SafeAt (F : Family (Addr n Slot) Repeat.End) : SplitLimit.Tree Slot → Prop
  | .leaf _ => True
  | .fork a b => SafeAt F a ∧ SafeAt F b ∧ Exact F (W.model n a) (W.model n b)

theorem safe_iff (t : SplitLimit.Tree Slot) :
    W.Safe t ↔ ∀ j, SafeAt (Fock (W.index j)) t := by
  induction t with
  | leaf e => simp only [W.Safe, SafeAt, forall_const]
  | fork a b ha hb =>
    simp only [W.Safe, ha, hb, SafeAt, forall_and]

theorem SafeAt.operator (x : Raw n) (hd : d ≠ 0)
    (h : SafeAt (Semi.displaced (Fock n) x d) t) :
    Semi.raw [t] d x = (W.model n t).wick (Semi.displaced (Fock n) x d) := by
  induction t with
  | leaf e => exact raw_leaf x d e
  | fork a b ha hb =>
    obtain ⟨hl,hr,hp⟩ := h
    rw [raw_fork, ha hl, hb hr, divided x hd hp, W.model]

theorem SafeAt.expectation (x : Raw n) (hd : d ≠ 0)
    (h : SafeAt (Semi.displaced (Fock n) x d) t) :
    Grid.gram 1 (Semi.raw [t] d x 1) = (t.grid n x : ℂ) := by
  rw [h.operator x hd, ← vact, FlatPair.vac_displaced, W.classical]

variable {F : Family (Addr n Slot) Repeat.End}

theorem SafeAt.insertLinear (h : SafeAt F t) {e : E} (he : degree e ≤ 1) :
    SafeAt F (.fork t (.leaf e)) := by
  refine ⟨h, trivial, Exact.symm ?_⟩
  apply exact_words (p := fun l => l.length ≤ 1) (q := fun _ => True)
    (fun i hi _ => le_trans (degree_grid _ e i hi) he) (fun _ _ _ => trivial)
  intro l m hl _
  cases l with
  | nil => exact Family.exact_symmetric _ _ _ (by simp)
  | cons a l =>
    have hz : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst l
    exact Family.exact_linear _ _ _

theorem SafeAt.probes (h : SafeAt F t) (es : List E) (he : ∀ e ∈ es, degree e ≤ 1) :
    SafeAt F (W.probe t es) := by
  induction es generalizing t with
  | nil => exact h
  | cons e es ih =>
    exact ih (h.insertLinear (he e (by simp))) (fun a ha => he a (by simp [ha]))

#print axioms SafeAt
#print axioms safe_iff
#print axioms SafeAt.operator
#print axioms SafeAt.expectation
#print axioms SafeAt.insertLinear
#print axioms SafeAt.probes
end ADM.Split.NodalWick
