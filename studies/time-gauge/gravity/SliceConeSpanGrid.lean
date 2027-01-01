import SliceConeSpanMetric

/-! # A translated cubic array of separated sites -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Filter Set ContinuousMeter Endpoint.TwoSite
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

/-- A unit cube inside the period box. The index is the full n³ array. -/
def grid (n : ℕ) (p : Fin 3 → Fin n) : X := fun i => ((p i).val : ℝ) / (n : ℝ)

theorem grid_card (n : ℕ) : Fintype.card (Fin 3 → Fin n) = n^3 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

variable {n : ℕ} {p q : Fin 3 → Fin n}

theorem grid_range (p : Fin 3 → Fin n) (i : Fin 3) : 0 ≤ grid n p i ∧ grid n p i < 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (p i).isLt
  refine ⟨by unfold grid; positivity,(div_lt_one hn).mpr ?_⟩
  exact_mod_cast (p i).isLt

/-- The coordinate lower bound holds on any axis where the grid
indices differ. There is no loss proportional to the dimension. -/
theorem grid_axis (i : Fin 3) (hne : p i ≠ q i) :
    1 / (π * (n:ℝ)) ≤ chord (grid n p) (grid n q) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (p i).isLt
  obtain ⟨hp,hp'⟩ := grid_range p i
  obtain ⟨hq,hq'⟩ := grid_range q i
  have hx : |grid n p i - grid n q i| ≤ π :=
    abs_le.mpr ⟨by linarith [Real.two_le_pi],by linarith [Real.two_le_pi]⟩
  have hd : 1 ≤ |((p i).val:ℝ) - ((q i).val:ℝ)| := by
    have hh : (p i).val ≠ (q i).val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hh with h|h
    · have ht : ((p i).val:ℝ) + 1 ≤ ((q i).val:ℝ) := by exact_mod_cast h
      linarith [neg_le_abs (((p i).val:ℝ) - ((q i).val:ℝ))]
    · have ht : ((q i).val:ℝ) + 1 ≤ ((p i).val:ℝ) := by exact_mod_cast h
      linarith [le_abs_self (((p i).val:ℝ) - ((q i).val:ℝ))]
  refine le_trans ?_ (chord_lower _ _ i hx)
  rw [grid,grid,← sub_div,abs_div,abs_of_pos hn,div_div,mul_comm π]
  exact div_le_div_of_nonneg_right hd (by positivity)

theorem grid_separation (hne : p ≠ q) :
    1 / (π * (n:ℝ)) ≤ chord (grid n p) (grid n q) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact grid_axis i hi

theorem grid_translate (z : X) (hne : p ≠ q) :
    1 / (π * (n:ℝ)) ≤ chord (z + grid n p) (z + grid n q) := by
  rw [chord_add_left]
  exact grid_separation hne

theorem grid_separated (z : X) (hne : p ≠ q) :
    SlopeSeparated (z + grid n p) (z + grid n q) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (p 0).isLt
  exact chord_pos_iff.mp ((by positivity : 0 < 1 / (π * (n:ℝ))).trans_le
    (grid_translate z hne))

theorem grid_injective (n : ℕ) (z : X) :
    Function.Injective (fun p => Quotient.mk (periods step) (z + grid n p)) := by
  intro p q he
  by_contra h
  have hpos := chord_pos_iff.mpr (grid_separated z h)
  exact hpos.ne' ((chord_zero_iff _ _).mpr (Quotient.exact he))

#print axioms grid_card
#print axioms grid_axis
#print axioms grid_separation
#print axioms grid_translate
#print axioms grid_separated
#print axioms grid_injective

end ADM.Slice.LocalAction.Torus
