import ModularTime.NoLoss

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {u : ι → H} {s : Finset ι}

def Uniform (u : ι → H) (s : Finset ι) (C : ℝ) :=
  ∀ l : List ι, (∀ i ∈ l, i ∈ s) → ∀ x, variation u l x ≤ C * loss u l x

theorem properBound (h : s.Nonempty)
    (ih : ∀ t ⊂ s, ∃ C : ℝ, 0 ≤ C ∧ Uniform u t C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : List ι, (∀ i ∈ l, i ∈ s) → (¬ ∀ i ∈ s, i ∈ l) →
      ∀ x, variation u l x ≤ C * loss u l x := by
  classical
  have r (i : s) : ∃ C : ℝ, 0 ≤ C ∧ Uniform u (s.erase i.val) C :=
    ih _ (Finset.erase_ssubset i.property)
  choose A a b using r
  have e : (Finset.univ : Finset s).Nonempty := by
    obtain ⟨i,hi⟩ := h; exact ⟨⟨i,hi⟩,Finset.mem_univ _⟩
  refine ⟨Finset.univ.sup' e A,?_,?_⟩
  · obtain ⟨i,hi⟩ := e
    exact (a i).trans (Finset.le_sup' A hi)
  intro l hl skip x
  push_neg at skip
  obtain ⟨i,m,n⟩ := skip
  let t : s := ⟨i,m⟩
  have g : ∀ j ∈ l, j ∈ s.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun z => n (z ▸ hj),hl j hj⟩
  exact (b t l g x).trans (mul_le_mul_of_nonneg_right (Finset.le_sup' A (Finset.mem_univ t))
    (lossPos _ _ _))

theorem sweep {l : List ι} (e : s.Nonempty) (spans : ∀ i ∈ s, i ∈ l) :
    ∃ (p : List ι) (a : ι) (r : List ι), l = (p++[a])++r ∧
      (¬ ∀ i ∈ s, i ∈ p) ∧ (∀ i ∈ s, i ∈ p++[a]) := by
  classical
  have h : ∃ n : ℕ, ∀ i ∈ s, i ∈ l.take n := ⟨l.length,by simpa⟩
  have m := Nat.find_spec h
  have ne : Nat.find h ≠ 0 := by
    obtain ⟨i,hi⟩ := e
    intro z
    have t := m i hi
    rw [z,List.take_zero] at t
    exact List.not_mem_nil t
  have le : Nat.find h ≤ l.length := Nat.find_min' h (by simpa)
  let k := Nat.find h - 1
  have p : k < l.length := by unfold k; omega
  have a := Nat.find_min h (show k < Nat.find h by unfold k; omega)
  have v : k+1 = Nat.find h := by unfold k; omega
  refine ⟨l.take k,l[k],l.drop (k+1),?_,a,?_⟩
  · rw [← List.take_succ_eq_append_getElem p,List.take_append_drop]
  · rwa [← List.take_succ_eq_append_getElem p,v]

end ModularTime.Depth

