import ClockFlow.Extremizers

/-! For three or more positive strengths the exact last ambiguous
reading depends only on the total and the three smallest angles. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Real
variable {P : Type*} [Fintype P] {r : P → ℝ}

theorem first_three (h : Budget r) (n : 3 ≤ Fintype.card P) :
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      Floors r (arctan (r i)) (arctan (r j)) (arctan (r k)) ∧
      arctan (r i)+arctan (r j)+arctan (r k) ≤ angle r univ := by
  classical
  have p : 0 < (univ : Finset P).card := by rw [card_univ]; omega
  obtain ⟨i,hi,m⟩ := univ.exists_min_image (fun i => arctan (r i)) (card_pos.mp p)
  have q : 0 < (univ.erase i).card := by rw [card_erase_of_mem hi,card_univ]; omega
  obtain ⟨j,hj,l⟩ := (univ.erase i).exists_min_image (fun i => arctan (r i)) (card_pos.mp q)
  have t : 0 < ((univ.erase i).erase j).card := by
    rw [card_erase_of_mem hj,card_erase_of_mem hi,card_univ]; omega
  obtain ⟨k,hk,d⟩ := ((univ.erase i).erase j).exists_min_image (fun i => arctan (r i))
    (card_pos.mp t)
  have ji := (mem_erase.mp hj).1
  have kj := (mem_erase.mp hk).1
  have ki := (mem_erase.mp (mem_erase.mp hk).2).1
  have sec (x) (ne : x ≠ i) : arctan (r j) ≤ arctan (r x) :=
    l x (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have tri (x) (ni : x ≠ i) (nj : x ≠ j) : arctan (r k) ≤ arctan (r x) :=
    d x (mem_erase.mpr ⟨nj,mem_erase.mpr ⟨ni,mem_univ _⟩⟩)
  refine ⟨i,j,k,ji.symm,kj.symm,ki.symm,?_,?_⟩
  · refine ⟨arctan_pos.mpr (h.pos i),m j (mem_univ _),sec k ki,fun i => m i (mem_univ _),?_,?_⟩
    · intro u v ne
      by_cases u' : u = i
      · exact Or.inr (sec v (u' ▸ ne.symm))
      exact Or.inl (sec u u')
    · intro u v w a b c
      by_contra! q'
      have small (x) (lt : arctan (r x) < arctan (r k)) : x = i ∨ x = j := by
        by_contra! e
        exact lt.not_ge (tri x e.1 e.2)
      have x := small _ q'.1
      have y := small _ q'.2.1
      have z := small _ q'.2.2
      rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> rcases z with rfl|rfl <;> contradiction
  · calc
      _ = angle r {i,j,k} := by simp [angle,ji.symm,ki.symm,kj.symm,add_assoc]
      _ ≤ _ := angle_mono h.pos (subset_univ _)

theorem optimal_threshold (h : Budget r) (n : 3 ≤ Fintype.card P) :
    ∃ a b c, Floors r a b c ∧
      let M := ceiling (angle r univ) a b c
      Realizes r M ∧ M < tan (angle r univ) ∧
      ∀ (S : Matrix P P ℝ) x, Census.Signs S → Responds r S x →
        (M < reading r x ↔ ∃ l, Line (kernel S) Complex.I l) := by
  obtain ⟨i,j,k,ij,jk,ik,f,le⟩ := first_three h n
  have lt := strict_ceiling f.pos f.ab f.bc le h.small
  refine ⟨_,_,_,f,realizes_ceiling h ij jk ik,lt,?_⟩
  intro S x s v
  constructor
  · exact sharp_test h s v f
  rintro ⟨l,w⟩
  rw [attained h.safe v w,tangent_limit]
  exact lt

end ClockFlow.Envelope
