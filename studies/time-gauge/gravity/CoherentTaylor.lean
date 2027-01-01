import CoherentTaylorForm

/-! # Exact finite coherent reconstruction of the phase jet

The real coordinate is a parameter. Only derivatives in the complex phase
coordinates occur. The two cutoff tests are independent, so the result applies
to arbitrary finite supports, including supports with gaps.
-/

noncomputable section
namespace ADM.Quantum.Bargmann
open Filter
open scoped ContDiff ComplexConjugate Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Finset (Multiset ι)} {s : ℝ} {f : Phase ι → ℂ}
variable {w : List (Label ι)} {n : ℕ}

/-- The exact projection of every jet onto its two occupation indices.
Regularity is only needed through the requested order at the evaluation point. -/
theorem jet_coherentForm_entry_fin (E : Finset (Multiset ι)) (w : List (Label ι))
    (hf : ContDiffAt ℝ w.length f (origin s)) :
    jet w (coherentForm E (entry f s)) (origin s) =
      if wordOcc true w ∈ E ∧ wordOcc false w ∈ E then jet w f (origin s) else 0 := by
  rw [jet_coherentForm]
  split
  · rw [entry, div_mul_cancel₀ _ (weight_pair_ne_zero _ _)]
    exact (jet_perm_fin (perm_labels_wordOcc w) hf).symm
  · rfl

theorem jet_coherentForm_entry_of_mem
    (hμ : wordOcc true w ∈ E) (hν : wordOcc false w ∈ E)
    (hf : ContDiffAt ℝ ∞ f (origin s)) :
    jet w (coherentForm E (entry f s)) (origin s) = jet w f (origin s) := by
  rw [jet_coherentForm_entry_fin E w (contDiffAt_infty.mp hf _), if_pos ⟨hμ,hν⟩]

/-- On a cutoff containing all occupations of size at most `n`, each word of
length at most `n` is reproduced. The hypothesis on `f` is local and finite. -/
theorem jet_coherentTaylor_fin
    (hE : ∀ μ : Multiset ι, μ.card ≤ n → μ ∈ E) (hw : w.length ≤ n)
    (hf : ContDiffAt ℝ w.length f (origin s)) :
    jet w (coherentForm E (entry f s)) (origin s) = jet w f (origin s) := by
  have h (b : Bool) := hE (wordOcc b w) ((wordOcc_card_le b w).trans hw)
  rw [jet_coherentForm_entry_fin E w hf, if_pos ⟨h true, h false⟩]

/-- Expanded coherent-state formula with the square-root factorial normalization. -/
theorem jet_coherentTaylor
    (hE : ∀ μ : Multiset ι, μ.card ≤ n → μ ∈ E) (hw : w.length ≤ n)
    (hf : ContDiffAt ℝ ∞ f (origin s)) :
    jet w (fun x => ∑ μ ∈ E, ∑ ν ∈ E,
      conj (mono μ x.2 / (weight μ : ℂ)) * entry f s μ ν * (mono ν x.2 / (weight ν : ℂ)))
      (origin s) = jet w f (origin s) :=
  jet_coherentTaylor_fin hE hw (contDiffAt_infty.mp hf _)

variable {A B : Multiset ι → Multiset ι → ℂ} {μ ν : Multiset ι}

/-- Canonically ordered derivatives need no permutation theorem or smoothness
assumption. The coefficient is defined from this precise order. -/
theorem jet_coherentForm_entry_labels (f : Phase ι → ℂ) (s : ℝ) (hμ : μ ∈ E) (hν : ν ∈ E) :
    jet (labels μ ν) (coherentForm E (entry f s)) (origin s) =
      jet (labels μ ν) f (origin s) := by
  rw [jet_coherentForm]
  simp only [wordOcc_labels, ↓reduceIte, Bool.false_eq_true]
  rw [if_pos ⟨hμ,hν⟩, entry, div_mul_cancel₀ _ (weight_pair_ne_zero μ ν)]

/-- Matching even one canonical jet forces the corresponding coefficient.
No regularity or permutation of the target is needed for this direction. -/
theorem coherentForm_unique_entry (hμ : μ ∈ E) (hν : ν ∈ E)
    (h : jet (labels μ ν) (coherentForm E A) (origin s) =
      jet (labels μ ν) f (origin s)) : A μ ν = entry f s μ ν := by
  have he := entry_coherentForm E A s μ ν
  rw [if_pos ⟨hμ,hν⟩] at he
  rw [← he, entry, entry, h]

/-- A total order bound only forces the entries with the corresponding
total occupation bound, even when the retained block is larger. -/
theorem coherentTaylor_unique (hμ : μ ∈ E) (hν : ν ∈ E) (hsize : μ.card + ν.card ≤ n)
    (h : ∀ v : List (Label ι), v.length ≤ n →
      jet v (coherentForm E A) (origin s) = jet v f (origin s)) :
    A μ ν = entry f s μ ν :=
  coherentForm_unique_entry hμ hν (h _ (by simpa [labels] using hsize))

/-- Equality through total order `n` fixes precisely the triangular part of
the matrix. Entries above this total degree can be chosen freely. -/
theorem coherentTaylor_iff
    (hE : ∀ σ : Multiset ι, σ.card ≤ n → σ ∈ E)
    (hf : ContDiffAt ℝ n f (origin s)) :
    (∀ v : List (Label ι), v.length ≤ n →
      jet v (coherentForm E A) (origin s) = jet v f (origin s)) ↔
      ∀ μ ∈ E, ∀ ν ∈ E, μ.card + ν.card ≤ n → A μ ν = entry f s μ ν := by
  constructor
  · intro h μ hμ ν hν hsize
    exact coherentTaylor_unique hμ hν hsize h
  · intro h v hv
    have hm (b : Bool) := hE (wordOcc b v) ((wordOcc_card_le b v).trans hv)
    have he := h _ (hm true) _ (hm false) ((wordOcc_card_add v).trans_le hv)
    rw [← jet_coherentTaylor_fin hE hv (hf.of_le (Nat.cast_le.mpr hv)),
      jet_coherentForm, jet_coherentForm, he]

/-- Equality of the two germs is equivalent to equality of the retained matrices. -/
theorem coherentForm_germ_eq_iff (s : ℝ) :
    (coherentForm E A =ᶠ[𝓝 (origin s)] coherentForm E B) ↔
      ∀ μ ∈ E, ∀ ν ∈ E, A μ ν = B μ ν := by
  constructor
  · intro h μ hμ ν hν
    have he := coherentForm_unique_entry hμ hν (jet_congr_at (labels μ ν) h)
    rwa [entry_coherentForm, if_pos ⟨hμ,hν⟩] at he
  · intro h
    apply EventuallyEq.of_eq
    funext x
    unfold coherentForm
    refine Finset.sum_congr rfl fun μ hμ => Finset.sum_congr rfl fun ν hν => ?_
    rw [h μ hμ ν hν]

#print axioms jet_coherentForm_entry_fin
#print axioms jet_coherentForm_entry_of_mem
#print axioms jet_coherentTaylor_fin
#print axioms jet_coherentTaylor
#print axioms jet_coherentForm_entry_labels
#print axioms coherentForm_unique_entry
#print axioms coherentTaylor_unique
#print axioms coherentTaylor_iff
#print axioms coherentForm_germ_eq_iff
end ADM.Quantum.Bargmann
