import CoherentTaylorBase

/-! # Occupation counts and the exact jet of a mixed monomial at the origin -/
noncomputable section
namespace ADM.Quantum.Bargmann

variable {ι : Type}

/-- The multiplicities of the indices carrying the selected sign in a derivative word. -/
def wordOcc (b : Bool) (w : List (Label ι)) : Multiset ι :=
  (w.filterMap fun l => if l.2 = b then some l.1 else none : List ι)

@[simp] theorem wordOcc_nil (b : Bool) : wordOcc (ι := ι) b [] = 0 := rfl

theorem wordOcc_cons (b c : Bool) (i : ι) (w : List (Label ι)) :
    wordOcc b ((i,c) :: w) = if c = b then i ::ₘ wordOcc b w else wordOcc b w := by
  cases b <;> cases c <;> rfl

theorem wordOcc_append (b : Bool) (v w : List (Label ι)) :
    wordOcc b (v ++ w) = wordOcc b v + wordOcc b w := by
  simp only [wordOcc, List.filterMap_append, Multiset.coe_add]

theorem wordOcc_snoc (b c : Bool) (w : List (Label ι)) (i : ι) :
    wordOcc b (w ++ [(i,c)]) = if c = b then i ::ₘ wordOcc b w else wordOcc b w := by
  rw [wordOcc_append, add_comm, wordOcc_cons, wordOcc_nil]
  split <;> simp [Multiset.singleton_add]

private theorem wordOcc_tag (b c : Bool) (v : List ι) :
    wordOcc b (v.map fun i => (i,c)) = if c = b then (v : Multiset ι) else 0 := by
  induction v with
  | nil => simp
  | cons i v ih =>
    rw [List.map_cons, wordOcc_cons, ih]
    split <;> rfl

@[simp] theorem wordOcc_labels (b : Bool) (μ ν : Multiset ι) :
    wordOcc b (labels μ ν) = if b then μ else ν := by
  cases b <;> simp [labels, wordOcc_append, wordOcc_tag]

theorem perm_labels_wordOcc (w : List (Label ι)) :
    w.Perm (labels (wordOcc true w) (wordOcc false w)) := by
  rw [← Multiset.coe_eq_coe, labels, ← Multiset.coe_add, ← Multiset.map_coe,
    ← Multiset.map_coe, Multiset.coe_toList, Multiset.coe_toList]
  induction w with
  | nil => simp
  | cons l w ih =>
    rcases l with ⟨i,b⟩
    cases b <;> simp [wordOcc_cons, Multiset.add_cons, Multiset.cons_add, ← ih]

theorem wordOcc_card_add (w : List (Label ι)) :
    (wordOcc true w).card + (wordOcc false w).card = w.length := by
  simpa [labels] using (perm_labels_wordOcc w).length_eq.symm

theorem wordOcc_card_le (b : Bool) (w : List (Label ι)) : (wordOcc b w).card ≤ w.length := by
  rw [← wordOcc_card_add w]
  cases b
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

variable [Fintype ι] [DecidableEq ι]

theorem weight_sq_cons (i : ι) (μ : Multiset ι) :
    (weight (i ::ₘ μ) : ℂ) ^ 2 = ((μ.count i : ℂ) + 1) * (weight μ : ℂ) ^ 2 := by
  have hsq (σ : Multiset ι) : (weight σ : ℂ) ^ 2 =
      ∏ j : ι, ((σ.count j).factorial : ℂ) := by
    rw [← Complex.ofReal_pow, weight, Real.sq_sqrt, Complex.ofReal_prod]
    · simp
    · exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  rw [hsq, hsq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j : ι => ((μ.count j).factorial : ℂ))
      (Finset.mem_univ i), Multiset.count_cons_self, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hj).1]

private def occDelta (σ μ : Multiset ι) : ℂ :=
  if μ = σ then (weight μ : ℂ) ^ 2 else 0

private theorem occDelta_cons (i : ι) (σ μ : Multiset ι) :
    occDelta (i ::ₘ σ) μ = (μ.count i : ℂ) * occDelta σ (μ.erase i) := by
  by_cases h : i ∈ μ
  · obtain ⟨τ, rfl⟩ := Multiset.exists_cons_of_mem h
    simp only [occDelta, Multiset.cons_inj_right, Multiset.erase_cons_head,
      Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, weight_sq_cons]
    split <;> simp
  · have hne : μ ≠ i ::ₘ σ := by
      intro he
      exact h (he.symm ▸ Multiset.mem_cons_self i σ)
    simp [occDelta, hne, Multiset.count_eq_zero_of_notMem h]

private theorem jet_monoPair_delta (w : List (Label ι)) (s : ℝ) (μ ν : Multiset ι) :
    jet w (monoPair μ ν) (origin s) =
      occDelta (wordOcc true w) μ * occDelta (wordOcc false w) ν := by
  induction w using List.reverseRecOn generalizing μ ν with
  | nil =>
    by_cases hμ : μ = 0 <;> by_cases hν : ν = 0 <;>
      simp [monoPair, origin, mono_at_zero, occDelta, hμ, hν]
  | append_singleton w l ih =>
    rcases l with ⟨i,b⟩
    rw [jet_append, jet_cons, jet_nil, D_monoPair, wordOcc_snoc, wordOcc_snoc]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [jet_const_mul _ _ (monoPair_smooth μ (ν.erase i)).contDiffAt, ih, occDelta_cons]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte]
      rw [jet_const_mul _ _ (monoPair_smooth (μ.erase i) ν).contDiffAt, ih, occDelta_cons]
      ring

/-- The mixed monomial has just one nonzero jet up to permutation, with the full
product of the multiplicity factorials from the two occupations. -/
theorem jet_monoPair (w : List (Label ι)) (s : ℝ) (μ ν : Multiset ι) :
    jet w (monoPair μ ν) (origin s) =
      if μ = wordOcc true w ∧ ν = wordOcc false w then
        (weight μ : ℂ) ^ 2 * (weight ν : ℂ) ^ 2 else 0 := by
  rw [jet_monoPair_delta]
  by_cases hμ : μ = wordOcc true w <;> by_cases hν : ν = wordOcc false w <;>
    simp [occDelta, hμ, hν]

#print axioms perm_labels_wordOcc
#print axioms wordOcc_labels
#print axioms wordOcc_card_add
#print axioms weight_sq_cons
#print axioms jet_monoPair
end ADM.Quantum.Bargmann
