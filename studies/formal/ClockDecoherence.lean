import Formal.ClockQuantum

/-!
A finite ensemble is given by amplitude columns with their square-root
weights included. Dephasing preserves the entire joint record table.
No stationary or purity hypothesis is needed for its energy witness.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

open scoped ComplexConjugate

variable [Fintype V] [Fintype B] {Y : Type} [Fintype Y]

def prob (u : Y → Word G B → ℂ) (x : Word G B) : ℝ := ∑ i, Complex.normSq (u i x)

def total (u : Y → Word G B → ℂ) : ℝ := ∑ x, prob u x

def average (f : Policy G B) (D : Finset V) (u : Y → Word G B → ℂ) : ℝ :=
  ∑ i, (full f D).energy (u i)

def coherence (u : Y → Word G B → ℂ) (x y : Word G B) : ℂ :=
  ∑ i, conj (u i x) * u i y

/-- Only clock occupancies on S are resolved. All receipt registers
and payloads keep their joint probabilities. -/
def reading (S : Finset V) (x : Word G B) := S ∩ active x

def erased (S : Finset V) (u : Y → Word G B → ℂ) : Prop :=
  ∀ x y, reading S x ≠ reading S y → coherence u x y = 0

def split (S : Finset V) (u : Y → Word G B → ℂ) :
    (Finset V × Y) → Word G B → ℂ :=
  fun t x => if t.1 = reading S x then u t.2 x else 0

omit [DecidableEq V] [Fintype V] [Fintype B] in
theorem prob_nn (u : Y → Word G B → ℂ) (x : Word G B) : 0 ≤ prob u x :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem total_weight (u : Y → Word G B → ℂ) : total u = ∑ i, weight (u i) := by
  unfold total prob weight; rw [sum_comm]

omit [Fintype B] in
theorem fixed_table (S : Finset V) (u : Y → Word G B → ℂ) (x : Word G B) :
    prob (split S u) x = prob u x := by
  rw [prob,Fintype.sum_prod_type]
  simp [split,apply_ite Complex.normSq,prob]

theorem fixed_total (S : Finset V) (u : Y → Word G B → ℂ) :
    total (split S u) = total u := by simp only [total,fixed_table]

omit [Fintype B] in
theorem decoheres (S : Finset V) (u : Y → Word G B → ℂ) : erased S (split S u) := by
  intro x y n
  apply sum_eq_zero
  intro t _
  by_cases h : t.1 = reading S x
  · simp [split,h,n]
  · simp [split,h]

theorem expand_average (f : Policy G B) (D : Finset V) (u : Y → Word G B → ℂ) :
    average f D u = -∑ x, ∑ y, (full f D).val x y * (coherence u x y).re := by
  simp only [average,Kernel.expand,coherence,Complex.re_sum,mul_sum,sum_neg_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype B] in
theorem Flip.distinguishes {f : Policy G B} {x y : Word G B} {i : V} {S : Finset V}
    (m : Flip f i x y) (h : i ∈ S) : reading S x ≠ reading S y := by
  intro e
  have a : i ∈ reading S x ↔ i ∈ reading S y := by rw [e]
  simp only [reading,mem_inter,h,true_and,mem_active] at a
  rcases m with b|b
  · exact a.mpr b.on b.1.1
  · exact a.mp b.on b.1.1

theorem erased_terms (f : Policy G B) {S : Finset V} {u : Y → Word G B → ℂ}
    (e : erased S u) : average f univ u = average f (univ \ S) u := by
  rw [expand_average,expand_average]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : reading S x = reading S y
  · have iff : Neighbours f univ x y ↔ Neighbours f (univ \ S) x y := by
      constructor
      · rintro ⟨i,hi,b⟩
        exact ⟨i,mem_sdiff.mpr ⟨hi,fun k => b.distinguishes k h⟩,b⟩
      rintro ⟨i,hi,b⟩; exact ⟨i,(mem_sdiff.mp hi).1,b⟩
    simp only [full,hops,id_eq,iff]
  simp [e x y h]

theorem average_bound (f : Policy G B) (D : Finset V) (u : Y → Word G B → ℂ) :
    -score G D * total u ≤ average f D u := by
  rw [total_weight,mul_sum]
  exact sum_le_sum fun i _ => Kernel.energy_ge_of_bound (full_bound f D) (u i)

theorem erased_bound (f : Policy G B) {S : Finset V} {u : Y → Word G B → ℂ}
    (n : total u = 1) (e : erased S u) :
    -score G univ + price G S ≤ average f univ u := by
  have h := score_diff G univ S
  rw [univ_inter] at h
  have k := average_bound f (univ \ S) u
  rw [n,mul_one,← erased_terms f e] at k
  linarith

theorem split_cost (f : Policy G B) (S : Finset V) {u : Y → Word G B → ℂ}
    (n : total u = 1) :
    (∀ x, prob (split S u) x = prob u x) ∧
      -score G univ + price G S ≤ average f univ (split S u) :=
  ⟨fixed_table _ _,erased_bound f ((fixed_total _ _).trans n) (decoheres _ _)⟩

theorem average_selection (f : Policy G B) (D : Finset V) (u : Y → Word G B → ℂ) :
    ∑ x, bill f D x * prob u x ≤ average f D u + score G D * total u := by
  simp only [prob,total_weight,mul_sum,average,← sum_add_distrib]
  rw [sum_comm]
  exact sum_le_sum fun i _ => priced_energy f D (u i)

end ClockNetwork
