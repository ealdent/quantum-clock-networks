import Formal.ClockCycleSpreadLayers

/-!
The common number of available spectral layers bounds every weighted triple of projections.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleSpread
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k l : ℕ} {d n : ℕ}
variable {α β γ : ℕ → ℝ} {P Q R : ℕ → Mat Z}

theorem depth_trace (p : Layers A α P) (e : i < Fintype.card Z) :
    min (P i).trace.re ((Fintype.card Z:ℝ) - (P i).trace.re) =
      (depth (Fintype.card Z) i : ℝ) := by
  rw [p.count i e,depth,Nat.cast_min,Nat.cast_sub e]

theorem rank_bound (p : Layers A α P) (q : Layers B β Q) (r : Layers C γ R)
    (e : i < Fintype.card Z) (f : j < Fintype.card Z) (g : k < Fintype.card Z) :
    4 * |imag (P i) (Q j) (R k)| ≤
      (min (depth (Fintype.card Z) i)
        (min (depth (Fintype.card Z) j) (depth (Fintype.card Z) k)) : ℕ) := by
  have a := p.piece _ e
  have b := q.piece _ f
  have c := r.piece _ g
  rw [Nat.cast_min,Nat.cast_min,← depth_trace p e,← depth_trace q f,← depth_trace r g]
  exact le_min (by rw [rotate,rotate];exact side b c a)
    (le_min (by rw [rotate];exact side c a b) (side a b c))

theorem count (d i j k : ℕ) (α β γ : ℕ → ℝ) :
    ∑ l ∈ range (d/2), term d α l i * term d β l j * term d γ l k =
      ((min (depth d i) (min (depth d j) (depth d k)) : ℕ):ℝ) *
        (dropAt α i * dropAt β j * dropAt γ k) := by
  let m := min (depth d i) (min (depth d j) (depth d k))
  have h : m ≤ d/2 := (min_le_left _ _).trans (depth_bound d i)
  have a : (range (d/2)).filter (fun l => l < m) = range m := by
    ext l;simp only [mem_filter,mem_range];omega
  have b (l : ℕ) : term d α l i * term d β l j * term d γ l k =
      if l < m then dropAt α i * dropAt β j * dropAt γ k else 0 := by
    simp only [term,m,lt_min_iff]
    split_ifs <;> simp_all
  simp_rw [b]
  rw [← sum_filter,a,sum_const,card_range,nsmul_eq_mul]

theorem single (p : Layers A α P) (q : Layers B β Q) (r : Layers C γ R)
    (e : i < Fintype.card Z) (f : j < Fintype.card Z) (g : k < Fintype.card Z) :
    |4*(dropAt α i * dropAt β j * dropAt γ k * imag (P i) (Q j) (R k))| ≤
      ∑ l ∈ range (Fintype.card Z/2), term (Fintype.card Z) α l i *
        term (Fintype.card Z) β l j * term (Fintype.card Z) γ l k := by
  have s := mul_nonneg (mul_nonneg (drop_nn p.valid e) (drop_nn q.valid f)) (drop_nn r.valid g)
  rw [count,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_nonneg s,
    mul_comm _ |imag _ _ _|,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (rank_bound p q r e f g) s

end ClockNetwork.CycleSpread
