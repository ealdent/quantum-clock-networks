import SplitBlock

/-! # Incidence and degree under polynomial operations -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

namespace Block
variable {R S T : List ι → Prop} {P Q : Block ι} (a : ℝ) {l : List ι}

/-- Ignore zero coefficients for geometric incidence. They are kept
when bounding the size of the expression. -/
def On (P : Block ι) (R : List ι → Prop) :=
  ∀ i ∈ P.terms, P.c i ≠ 0 → R (P.w i)

theorem On.mono (h : P.On R) (hr : ∀ l, R l → S l) : P.On S :=
  fun i hi hc => hr _ (h i hi hc)

theorem on_atom (h : R l) : (atom a l).On R := fun _ _ _ => h

theorem on_zero (R : List ι → Prop) (l : List ι) : (atom 0 l).On R :=
  fun _ _ hi => (hi rfl).elim

theorem On.scale (h : P.On R) : (P.scale a).On R := by
  intro i hi hc
  exact h i hi (right_ne_zero_of_mul hc)

theorem On.plus (h : P.On R) (g : Q.On R) : (P.plus Q).On R := by
  rintro (i|j) ht
  · exact h i (Finset.inl_mem_disjSum.mp ht)
  · exact g j (Finset.inr_mem_disjSum.mp ht)

theorem On.prod (h : P.On R) (g : Q.On S)
    (k : ∀ l m, R l → S m → T (l++m)) : (P.prod Q).On T := by
  rintro ⟨i,j⟩ ht hc
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp ht
  exact k _ _ (h i hi (left_ne_zero_of_mul hc)) (g j hj (right_ne_zero_of_mul hc))

theorem on_collect (U : Finset α) {f : α → Block ι} (h : ∀ i ∈ U, (f i).On R) :
    (collect U f).On R := by
  rintro ⟨i,j⟩ ht
  obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp ht
  exact h i hi j hj

variable {d e : ℕ}

theorem deg_atom (h : l.length ≤ d) : (atom a l).Degree d := fun _ _ => h
theorem Degree.scale (h : P.Degree d) : (P.scale a).Degree d := h
theorem Degree.plus (h : P.Degree d) (g : Q.Degree e) :
    (P.plus Q).Degree (max d e) := by
  rintro (i|j) ht
  · exact (h i (Finset.inl_mem_disjSum.mp ht)).trans (le_max_left _ _)
  · exact (g j (Finset.inr_mem_disjSum.mp ht)).trans (le_max_right _ _)

theorem Degree.prod (h : P.Degree d) (g : Q.Degree e) : (P.prod Q).Degree (d+e) := by
  rintro ⟨i,j⟩ ht
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp ht
  change (P.w i ++ Q.w j).length ≤ d+e
  rw [List.length_append]
  exact Nat.add_le_add (h i hi) (g j hj)

theorem deg_collect (U : Finset α) {f : α → Block ι} (h : ∀ i ∈ U, (f i).Degree d) :
    (collect U f).Degree d := by
  rintro ⟨i,j⟩ ht
  obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp ht
  exact h i hi j hj
end Block

#print axioms Block.On.mono
#print axioms Block.on_atom
#print axioms Block.on_zero
#print axioms Block.On.scale
#print axioms Block.On.plus
#print axioms Block.On.prod
#print axioms Block.on_collect
#print axioms Block.deg_atom
#print axioms Block.Degree.scale
#print axioms Block.Degree.plus
#print axioms Block.Degree.prod
#print axioms Block.deg_collect

end ADM.Split
