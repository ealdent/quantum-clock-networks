import Frontiers.path_capacity.extensions.Propagate

/-! Exhaustion by a finite chain. Only a common bound on the second
moment of arbitrary finite selections is needed. The separate measure
specialization derives this bound from an ordinary finite integral. -/
namespace PathContact
open Finset
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : Data E} {V : ℝ}

def Budget (d : Data E) (V : ℝ) : Prop :=
  ∀ I : Finset ℝ, (∀ r ∈ I, r ∈ d.S) → (∑ r ∈ I, spend d r) ≤ V

def Prefix (d : Data E) (t : ℝ) (I : Finset ℝ) : Prop :=
  Leaves d t ∧ (∀ r ∈ I, r ≤ t ∧ Interior d r) ∧
  ∀ r ∈ d.S, r ≤ t → r = 0 ∨ r ∈ I

def Exhausts (d : Data E) (I : Finset ℝ) : Prop :=
  (∀ r ∈ I, Interior d r) ∧ (∀ r, r ∈ d.S ↔ r = 0 ∨ r = d.L ∨ r ∈ I) ∧
    d.p d.L = d.p 0 ∧ spend d d.L = d.b^2/d.p 0

theorem empty (h : Laws d) : Prefix d 0 ∅ :=
  ⟨(initial h).2.1, fun _ e => False.elim (Finset.notMem_empty _ e),
    fun _ hr le => Or.inl (le_antisymm le (h.range hr).1)⟩

theorem advance_or_end (h : Laws d) {t : ℝ} {I : Finset ℝ} (pre : Prefix d t I) :
    Exhausts d I ∨ ∃ z, z ∉ I ∧ Prefix d z (insert z I) := by
  obtain ⟨z,next⟩ := advance h pre.1
  have after := next.2.2.1
  have gap := next.2.2.2
  rcases (h.range next.2.1).2.eq_or_lt with last|more
  · subst z
    left
    refine ⟨fun r hr => (pre.2.1 r hr).2,fun r => ⟨fun hr => ?_,?_⟩,terminal h pre.1 next⟩
    · rcases le_or_gt r t with le|gt
      · exact (pre.2.2 r hr le).imp_right Or.inr
      · exact Or.inr (Or.inl (le_antisymm (h.range hr).2 (gap r hr gt)))
    · rintro (rfl|rfl|mem)
      · exact h.first
      · exact h.last
      · exact (pre.2.1 r mem).2.1.1
  · have inside := turn h pre.1 next more
    refine Or.inr ⟨z,fun hz => after.not_ge (pre.2.1 z hz).1,inside.1,?_,?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl|mem
      · exact ⟨le_rfl,inside⟩
      · exact ⟨(pre.2.1 r mem).1.trans after.le,(pre.2.1 r mem).2⟩
    · intro r hr le
      rcases le_or_gt r t with old|gt
      · exact (pre.2.2 r hr old).imp_right (Finset.mem_insert_of_mem)
      · exact Or.inr (Finset.mem_insert.mpr (Or.inl (le_antisymm le (gap r hr gt))))

theorem used (budget : Budget d V) {t : ℝ} {I : Finset ℝ} (pre : Prefix d t I) :
    (I.card : ℝ) * cost d ≤ V := by
  have b := budget I (fun r hr => (pre.2.1 r hr).2.1.1)
  rw [Finset.sum_eq_card_nsmul (b := cost d) (fun r hr => (pre.2.1 r hr).2.2.2.2.1),
    nsmul_eq_mul] at b
  exact b

/-- If no finite chain covered the support, one could visit n distinct
interior contacts for every n, each spending the same positive cost. -/
theorem exhaustion (h : Laws d) (budget : Budget d V) : ∃ I, Exhausts d I := by
  by_contra! no
  have run (n : ℕ) : ∃ t I, Prefix d t I ∧ I.card = n := by
    induction n with
    | zero => exact ⟨0,∅,empty h,rfl⟩
    | succ k ih =>
      obtain ⟨t,I,pre,card⟩ := ih
      obtain ⟨z,new,more⟩ := (advance_or_end h pre).resolve_left (no I)
      exact ⟨z,insert z I,more,by rw [Finset.card_insert_of_notMem new,card]⟩
  obtain ⟨n,large⟩ := exists_nat_gt (V / cost d)
  obtain ⟨t,I,pre,card⟩ := run n
  rw [← card] at large
  exact (used budget pre).not_gt ((div_lt_iff₀ (cost_pos h)).mp large)

def full (d : Data E) (I : Finset ℝ) := insert (0:ℝ) (insert d.L I)

theorem covers {I : Finset ℝ} (all : Exhausts d I) : (full d I : Set ℝ) = d.S := by
  ext t
  simp [full,all.2.1]

theorem finite_support (h : Laws d) (budget : Budget d V) : d.S.Finite := by
  obtain ⟨I,e⟩ := exhaustion h budget
  exact (covers e) ▸ Finset.finite_toSet (full d I)

theorem endpoint_half (h : Laws d) {I : Finset ℝ} (all : Exhausts d I) :
    (full d I).card = I.card + 2 ∧
    (∑ t ∈ full d I, spend d t) = 2*(I.card+1:ℝ)*d.b^2/d.p 0 := by
  have nL : d.L ∉ I := fun e => (all.1 _ e).1.2.1.false
  have n0 : 0 ∉ insert d.L I := by
    rw [mem_insert]
    exact not_or.mpr ⟨h.length.ne,fun e => (all.1 _ e).2.1.false⟩
  constructor
  · rw [full,card_insert_of_notMem n0,card_insert_of_notMem nL]
  · rw [full,sum_insert n0,sum_insert nL,(initial h).2.2,all.2.2.2,add_comm (d.b^2/d.p 0),
      add_comm _ (d.b^2/d.p 0)]
    have f := PathFlux.sum_flux I (spend d) (d.p 0) d.b (fun r hr => (all.1 r hr).2.2.2.1)
    linarith

theorem count (h : Laws d) (budget : Budget d V) :
    ∃ A : Finset ℝ, (A : Set ℝ) = d.S ∧
      2*((A.card:ℝ)-1)*d.b^2/d.p 0 = (∑ t ∈ A, spend d t) ∧
      2*((A.card:ℝ)-1)*d.b^2/d.p 0 ≤ V := by
  obtain ⟨I,e⟩ := exhaustion h budget
  obtain ⟨k,s⟩ := endpoint_half h e
  have r : 2*(((full d I).card:ℝ)-1)*d.b^2/d.p 0 = ∑ t ∈ full d I, spend d t := by
    rw [k,s]
    push_cast
    ring
  refine ⟨full d I,covers e,r,?_⟩
  rw [r]
  exact budget _ (by intro t ht; rw [← covers e]; exact ht)

theorem ceiling (h : Laws d) (budget : Budget d V) {W : ℝ}
    (var : V ≤ 50) (point : d.p 0 * W ≤ 1) (ratio : 5*d.L ≤ 8*W)
    (press : 1 ≤ 31000*d.b*d.L) :
    ∃ A : Finset ℝ, (A : Set ℝ) = d.S ∧ (A.card:ℝ) ≤ 1 + 40000000000*d.L := by
  obtain ⟨I,e⟩ := exhaustion h budget
  obtain ⟨k,s⟩ := endpoint_half h e
  have cap := budget (full d I) (by intro t ht; rw [← covers e]; exact ht)
  have c := PathCount.count_bound _ (I.card+1) _ _ _ W (initial h).1 h.length (by positivity)
    (cap.trans var) s point ratio press
  refine ⟨full d I,covers e,?_⟩
  rw [k]
  push_cast
  linarith

end
end PathContact
