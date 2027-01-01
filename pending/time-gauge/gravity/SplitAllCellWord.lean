import SplitAllCellGather
import SplitPackBase

/-! # Isolation gains for the Fourier and site-vacuum words -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM Cost
open Wave.Cube (Frequency side)
open Grid (gram)
open Cloud (S t Word ordered)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential

variable {k j : ℕ}

/-- The reference keeps precisely the kinetic words of the full expansion. -/
def retain (j : ℕ) (l : Word j Slot) : Grid.Op (CellSite j) Slot :=
  if l.length = 10 then (Peak.F (W.index j)).W l else 0

def reference (j : ℕ) (u v : CellPoly) : Grid.Op (CellSite j) Slot →ₗ[ℂ] ℂ :=
  gram u v • Cloud.test 1 1

theorem reference_apply (j : ℕ) (u v : CellPoly) (T : Grid.Op (CellSite j) Slot) :
    reference j u v T = gram 1 (T 1) * gram u v := mul_comm _ _

def marked {n : ℕ} (x : Fin k → Site n) (i : Fin k) : Bool :=
  decide (i ∈ Pack.isolates x)

def freeWeight (j : ℕ) (b : Bool) (l : Word j Slot) : ℝ :=
  if b then damp j l else 1

theorem freeWeight_nonneg (j : ℕ) (b : Bool) (l : Word j Slot) : 0 ≤ freeWeight j b l := by
  cases b
  · exact zero_le_one
  exact damp_nonneg _ _

private theorem separated {A : Type} [Ring A] [Algebra ℂ A]
    (F : Family (Addr (W.index j) Slot) A) (hc : F.C = Grid.C 1)
    (x : Fin k → CellSite j) (l : Fin k → Word j Slot)
    (hl : ∀ i, Admissible (x i) (l i)) (i : Fin k) (hi : marked x i = true)
    (m : Fin k) (hm : m ≠ i) : F.Apart (l i) (l m) := by
  have h : i ∈ Pack.isolates x := of_decide_eq_true hi
  intro a ha b hb
  have he := apart_words (hl i) (hl m) (Pack.mem_isolates.mp h m hm) a ha b hb
  rw [hc]
  exact ⟨Grid.C_other _ he,Grid.C_other _ he.symm⟩

private theorem reference_bound (j : ℕ) (u v : CellPoly) (w : Word j Slot) :
    ‖reference j u v ((Peak.F (W.index j)).W w)‖ ≤ ‖gram u v‖ * (t j)⁻¹ ^ w.length := by
  rw [reference_apply]
  cases w with
  | nil => simp [Grid.gram_unit]
  | cons a l =>
    rw [Peak.F,Cloud.vacuum_nonempty,zero_mul,norm_zero]
    exact mul_nonneg (norm_nonneg _) (damp_nonneg j _)

private theorem retain_le (j : ℕ) (u v : CellPoly) (l : Fin k → Word j Slot) :
    ‖reference j u v (List.ofFn fun i => retain j (l i)).prod‖ ≤
      ‖reference j u v (List.ofFn fun i => (Peak.F (W.index j)).W (l i)).prod‖ := by
  by_cases h : ∀ i, (l i).length = 10
  · simp [retain,h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  rw [List.prod_eq_zero (List.mem_ofFn.mpr ⟨i,if_neg hi⟩),map_zero,norm_zero]
  exact norm_nonneg _

/-- A bound with a free-letter factor for each isolated index. This controls
both representations even if the reference deletes a short word. -/
theorem free_words (k : ℕ) (u v : CellPoly) :
    ∃ D : ℝ, 0 < D ∧ ∀ j (x : Fin k → CellSite j) (l : Fin k → Word j Slot),
      (∀ i, Admissible (x i) (l i)) →
      ‖Cloud.test u v (List.ofFn fun i => (S j Slot).W (l i)).prod -
        reference j u v (List.ofFn fun i => retain j (l i)).prod‖ ≤
        D * ∏ i, freeWeight j (marked x i) (l i) := by
  obtain ⟨A,hA,h⟩ := Cloud.word_bound u v (k*10 + k*10)
  let K := Cloud.cost (k*10) k
  have hK : 0 < K := Cloud.cost_pos _ _
  refine ⟨K*A + K*‖gram u v‖,by positivity,fun j x l hl => ?_⟩
  have hi := inv_nonneg.mpr (Cloud.t_pos j).le
  have ht := inv_le_one_of_one_le₀ (Cloud.one_le_t j)
  have hp := marked_bound (S j Slot) (Cloud.test u v) 10 Cloud.contraction_bound
    A (t j)⁻¹ hA.le hi ht (h j) (marked x) l (fun i => (hl i).1)
    (separated _ rfl x l hl)
  have hq := marked_bound (Peak.F (W.index j)) (reference j u v) 10 Cloud.contraction_bound
    ‖gram u v‖ (t j)⁻¹ (norm_nonneg _) hi ht (fun w _ => reference_bound j u v w)
    (marked x) l (fun i => (hl i).1) (separated _ rfl x l hl)
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hp ((retain_le j u v l).trans hq))

#print axioms reference_apply
#print axioms freeWeight_nonneg
#print axioms free_words
end ADM.Split.Moment
