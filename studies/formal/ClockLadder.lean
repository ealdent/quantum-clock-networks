import Formal.ClockExpansion
import Formal.ClockProducts

/-!
Each side uses d−1 copies. At level k the first k copies on
the right and the last d−1−k on the left carry the excitation.
No projection changes the underlying sum Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

abbrev Slots (d : ℕ) := Fin (d-1)
abbrev Bank (d : ℕ) (X : Type) := Slots d → X

variable (k : ZMod d)

def initial (k : ZMod d) (i : Slots d) : Bool := decide (i.val < k.val)
def remaining (k : ZMod d) (i : Slots d) := !initial k i

theorem initial_count : count (initial k) = k.val := by
  have h : k.val ≤ d-1 := by have := k.val_lt; omega
  simp only [count,initial,decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k.val then 1 else 0),
    ← sum_range_add_sum_Ico _ h]
  have z : (∑ i ∈ Ico k.val (d-1), if i < k.val then 1 else 0) = 0 :=
    sum_eq_zero fun i p => if_neg (not_lt.mpr (mem_Ico.mp p).1)
  rw [z,add_zero]
  calc
    _ = ∑ _ ∈ range k.val, 1 :=
      sum_congr rfl fun i p => if_pos (mem_range.mp p)
    _ = _ := by simp

theorem complementary : count (remaining k) + k.val = d-1 := by
  rw [← initial_count,count,count,← sum_add_distrib]
  have a (i : Slots d) :
      (if remaining k i then 1 else 0) + (if initial k i then 1 else 0) = (1:ℕ) := by
    unfold remaining; cases initial k i <;> rfl
  simp [a,Slots]

theorem initial_inj : Function.Injective (initial (d:=d)) :=
  fun i j h => ZMod.val_injective _ (by rw [← initial_count,← initial_count j,h])

theorem remaining_inj : Function.Injective (remaining (d:=d)) := by
  intro i j h
  have a := complementary i
  rw [h] at a
  exact ZMod.val_injective _ (Nat.add_left_cancel (a.trans (complementary j).symm))

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)

def left (d : ℕ) [NeZero d] : Family (ZMod d) (Bank d X) where
  vec j := word P (remaining j)
  orth i j := by simp only [word_dot,remaining_inj.eq_iff]

def right (d : ℕ) [NeZero d] : Family (ZMod d) (Bank d X) where
  vec j := word P (initial j)
  orth i j := by simp only [word_dot,initial_inj.eq_iff]

def level (δ : ℝ) (k : ZMod d) : ℝ := ↑(d-1) + k.val * δ
def total (d : ℕ) (δ : ℝ) : ℝ := ↑(d-1) * (2 + δ)

theorem right_energy :
    Eigen (copies G (Slots d)) (level δ k) ((right P d).vec k) := by
  simpa only [right,level,Slots,initial_count,Fintype.card_fin] using word_energy P (initial k)

theorem left_energy :
    Eigen (copies G (Slots d)) (total d δ - level δ k) ((left P d).vec k) := by
  have a : ↑(count (remaining k)) + (k.val:ℝ) = ↑(d-1) := by exact_mod_cast complementary k
  have b : total d δ - level δ k = ↑(d-1) + ↑(count (remaining k)) * δ := by
    rw [level,total,← a]; ring
  rw [b]
  simpa only [left,Slots,Fintype.card_fin] using word_energy P (remaining k)

end ClockNetwork.Register
