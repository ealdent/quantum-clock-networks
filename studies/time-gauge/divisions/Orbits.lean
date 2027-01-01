import Schmidt
import Family

/- All blocks together. A physical vector is a family of rectangular
   matrices, one for each energy. The symmetries that respect a division
   act on each block by a unitary on the clock levels and a unitary on
   the levels of the rest. Every physical vector of length one has
   exactly one label, two vectors are exchanged by such a symmetry
   exactly when their labels agree, and every label occurs. The labels
   are those of `Family`, which counts them. -/
namespace Orbits
open Matrix

variable {ι : Type*} [Fintype ι] (m n : ι → ℕ)

/-- Two physical vectors that differ, in every block, by a unitary on the
    clock levels and a unitary on the levels of the rest. -/
def Same (A B : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ) : Prop :=
  ∀ e, Schmidt.Same (A e) (B e)

/-- A physical vector of length one. -/
def Normalized (A : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ) : Prop :=
  ∑ e, Schmidt.weight (A e) = 1

/-- The physical vector with a given label. -/
noncomputable def model (s : ∀ e, Fin (min (m e) (n e)) → ℝ) :
    ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ :=
  fun e => Schmidt.diag (m e) (n e) (s e)

omit [Fintype ι] in
/-- The complete invariants: the Schmidt coefficients of every block. -/
theorem same_iff (A B : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ) :
    Same m n A B ↔ ∀ e, (A e * (A e)ᴴ).charpoly = (B e * (B e)ᴴ).charpoly :=
  forall_congr' fun e => Schmidt.same_iff (A e) (B e)

/-- Every label occurs: its vector has length one. -/
theorem model_normalized (s : ∀ e, Fin (min (m e) (n e)) → ℝ)
    (hs : s ∈ Family.Labels fun e => min (m e) (n e)) : Normalized m n (model m n s) := by
  unfold Normalized model
  rw [← hs.2.2]
  exact Finset.sum_congr rfl fun e _ => Schmidt.diag_weight (s e) (hs.2.1 e)

/-- Every physical vector of length one has a label. -/
theorem label_exists (A : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ) (hA : Normalized m n A) :
    ∃ s ∈ Family.Labels fun e => min (m e) (n e), Same m n A (model m n s) := by
  choose s hs pos same using fun e => Schmidt.normal (A e)
  refine ⟨s, ⟨hs, pos, ?_⟩, same⟩
  rw [← hA]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Schmidt.diag_weight (s e) (pos e), ← Schmidt.weight_eq _ _ (same e)]

/-- Different labels give vectors that no such symmetry exchanges. -/
theorem label_unique (s s' : ∀ e, Fin (min (m e) (n e)) → ℝ)
    (hs : s ∈ Family.Labels fun e => min (m e) (n e))
    (hs' : s' ∈ Family.Labels fun e => min (m e) (n e))
    (h : Same m n (model m n s) (model m n s')) : s = s' :=
  funext fun e =>
    Schmidt.diag_injective (s e) (s' e) (hs.1 e) (hs'.1 e) (hs.2.1 e) (hs'.2.1 e) (h e)

/-- **One label for every physical vector of length one.** -/
theorem label (A : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ) (hA : Normalized m n A) :
    ∃! s, s ∈ (Family.Labels fun e => min (m e) (n e)) ∧ Same m n A (model m n s) := by
  obtain ⟨s, hs, h⟩ := label_exists m n A hA
  refine ⟨s, ⟨hs, h⟩, fun s' ⟨hs', h'⟩ => label_unique m n s' s hs' hs ?_⟩
  have k := (same_iff m n _ _).mp h
  have k' := (same_iff m n _ _).mp h'
  exact (same_iff m n _ _).mpr fun e => (k' e).symm.trans (k e)

omit [Fintype ι] in
/-- **Same label, same division.** Two physical vectors are exchanged by
    a symmetry that respects the division exactly when they have the same
    label. -/
theorem same_iff_label (A B : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ)
    (s : ∀ e, Fin (min (m e) (n e)) → ℝ) (h : Same m n A (model m n s)) :
    Same m n A B ↔ Same m n B (model m n s) := by
  have k := (same_iff m n _ _).mp h
  rw [same_iff, same_iff]
  exact ⟨fun j e => (j e).symm.trans (k e), fun j e => (k e).trans (j e).symm⟩

/-- **Riakhovskiy's count.** The labels of the divisions take
    `(B - 1) + ∑ e, (min (m e) (n e) - 1)` real numbers, where `B` is
    the number of energies at which both the clock and the rest have a
    level. -/
theorem count :
    Module.finrank ℝ (vectorSpan ℝ (Family.Labels fun e => min (m e) (n e)))
      = (Fintype.card {e // 0 < m e ∧ 0 < n e} - 1) + ∑ e, (min (m e) (n e) - 1) := by
  rw [Family.counted, Fintype.card_congr (Equiv.subtypeEquivRight fun e => lt_min_iff)]

/-- With levels at two or more shared energies the count is at least
    one. -/
theorem count_pos (h : 2 ≤ Fintype.card {e // 0 < m e ∧ 0 < n e}) :
    1 ≤ Module.finrank ℝ (vectorSpan ℝ (Family.Labels fun e => min (m e) (n e))) := by
  rw [count]
  omega

#print axioms same_iff
#print axioms model_normalized
#print axioms label_exists
#print axioms label_unique
#print axioms label
#print axioms same_iff_label
#print axioms count
#print axioms count_pos
end Orbits
