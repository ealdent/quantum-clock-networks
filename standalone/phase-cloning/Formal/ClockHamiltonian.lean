import Formal.ClockEncoding
import Formal.ClockComparison

/-!
The negative of this real symmetric matrix is the Hamiltonian.
Every off-diagonal 1 belongs to exactly one local term, and each
term is a collection of disjoint pairs of basis configurations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

section Matrix
variable {X : Type}

/-- Counting each permitted flip once is the same as summing the local terms. -/
def hops (f : Policy G B) (D : Finset V) (w : X → Word G B) : Kernel X where
  val a b := if Neighbours f D (w a) (w b) then 1 else 0
  nn _ _ := by split <;> norm_num
  symm a b := by
    rw [show Neighbours f D (w a) (w b) ↔ Neighbours f D (w b) (w a)
      from ⟨Neighbours.symm,Neighbours.symm⟩]

variable {f : Policy G B} {D : Finset V} {w : X → Word G B} {a b : X}

theorem hop_one (h : Neighbours f D (w a) (w b)) : (hops f D w).val a b = 1 := if_pos h

theorem hop_zero (h : ¬Neighbours f D (w a) (w b)) : (hops f D w).val a b = 0 := if_neg h

theorem hop_positive : 0 < (hops f D w).val a b ↔ Neighbours f D (w a) (w b) := by
  unfold hops; dsimp; split <;> simp_all

theorem hop_sum (f : Policy G B) (D : Finset V) (w : X → Word G B) (a b : X) :
    (hops f D w).val a b = ∑ i ∈ D, if Flip f i (w a) (w b) then (1 : ℝ) else 0 := by
  by_cases h : Neighbours f D (w a) (w b)
  · rw [hop_one h]
    obtain ⟨i,k,m⟩ := h
    rw [sum_eq_single_of_mem i k (fun j _ n => if_neg fun z => n (Flip.label z m)),if_pos m]
  rw [hop_zero h]
  exact (sum_eq_zero fun i k => if_neg fun z => h ⟨i,k,z⟩).symm

theorem hop_le {Y : Type} {C : Type} {v : Y → Word G C} {g : Policy G C}
    {E : Finset V} {s t : Y} (h : Neighbours f D (w a) (w b) → Neighbours g E (v s) (v t)) :
    (hops f D w).val a b ≤ (hops g E v).val s t := by
  by_cases u : Neighbours f D (w a) (w b)
  · rw [hop_one u,hop_one (h u)]
  rw [hop_zero u]; exact Kernel.nn ..

variable [Fintype X]

theorem hop_degree (f : Policy G B) (D : Finset V) {w : X → Word G B}
    (hw : Function.Injective w) (a : X) : (∑ b, (hops f D w).val a b) ≤ (D.card : ℝ) := by
  simp only [hop_sum]
  rw [sum_comm]
  have e : (D.card : ℝ) = ∑ _i ∈ D, (1 : ℝ) := by simp
  rw [e]
  apply sum_le_sum
  intro i _
  by_cases h : ∃ b, Flip f i (w a) (w b)
  · obtain ⟨b,m⟩ := h
    rw [sum_eq_single_of_mem b (mem_univ _) (fun j _ n =>
      if_neg fun z => n (hw (Flip.unique z m))),if_pos m]
  push_neg at h; simp [h]

end Matrix

omit [DecidableEq V] in
theorem Kernel.row_bound {X : Type} [Fintype X] (A : Kernel X) {r : ℝ}
    (h : ∀ i, (∑ j, A.val i j) ≤ r) : A.Bound r := by
  intro u
  let s := ∑ i, ∑ j, A.val i j * u i ^ 2
  have sym : (∑ i, ∑ j, A.val i j * u j ^ 2) = s := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [A.symm]
  have le : 2 * A.form u ≤ s + s := by
    conv_rhs => rhs; rw [← sym]
    unfold s Kernel.form Kernel.pair
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith [mul_nonneg (A.nn i j) (sq_nonneg (u i - u j))]
  have up : s ≤ r * mass u := by
    unfold s mass
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  linarith

theorem capacity {X : Type} [Fintype X] (f : Policy G B) (D : Finset V)
    {w : X → Word G B} (hw : Function.Injective w) :
    (hops f D w).Bound D.card :=
  Kernel.row_bound _ (hop_degree f D hw)

def block (f : Policy G B) (D : Finset V) (q : Word G B) : Kernel (Block f D q) :=
  hops f D Subtype.val

def clean (f : Policy G B) (D : Finset V) : Kernel (Clean f D) := block f D (blank G B)

def core (G : SimpleGraph V) (D : Finset V) : Kernel (Diagram G D) := clean (fixed G) D

def full (f : Policy G B) (D : Finset V) : Kernel (Word G B) := hops f D id

theorem block_connected (f : Policy G B) (D : Finset V) (q : Word G B) :
    (block f D q).Connected := by
  intro P ex step
  have reach (x : Word G B) (p : Grow f D q x) :
      P ⟨x,p⟩ ↔ P ⟨q,.start⟩ := by
    induction p with
    | start => rfl
    | @add y i r k a ih =>
      have one : 0 < (block f D q).val ⟨y,r⟩ ⟨_,r.add k a⟩ :=
        hop_positive.mpr ⟨i,k,Or.inl ⟨a,rfl⟩⟩
      exact Iff.trans ⟨fun z => step _ _ z (by rw [Kernel.symm]; exact one),
        fun z => step _ _ z one⟩ ih
  obtain ⟨⟨x,p⟩,u⟩ := ex
  rintro ⟨y,r⟩
  exact (reach _ r).mpr ((reach _ p).mp u)

section Finite
variable [Fintype V]

def score (G : SimpleGraph V) (D : Finset V) : ℝ := (core G D).radius

theorem project_bound {f : Policy G B} {D : Finset V} {q : Word G B}
    [Fintype B] : (block f D q).Bound (score G (D \ active q)) := by
  apply Kernel.dominated _ _ (project f D q) _ (core G _).bound
  intro x y
  apply hop_le
  rintro ⟨i,_,h⟩
  exact ⟨i,x.property.flip_live y.property h,project_flip x y h⟩

theorem clean_radius (f : Policy G B) (D : Finset V) [Fintype B] :
    (clean f D).radius = score G D := by
  apply Kernel.radius_equiv _ _ (forget f D)
  intro x y
  change (if Neighbours f D x.val y.val then (1 : ℝ) else 0) =
    if Neighbours (fixed G) D (forget f D x).val (forget f D y).val then 1 else 0
  simp only [Neighbours,forget_flip]
  split_ifs <;> rfl

end Finite

end ClockNetwork
