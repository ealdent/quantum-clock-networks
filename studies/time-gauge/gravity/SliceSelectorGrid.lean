import SliceSelectorPositive

/-! # Near-optimal packing at small half-chord on the full three-torus -/
noncomputable section
namespace ADM.Slice.Selector
open Pair MeasureTheory Set
open LocalAction.Torus (chord chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology ENNReal
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1300000

variable {n : ℕ} {δ : ℝ}

/-- Full-period cubic lattice with n samples in each circle. -/
def lattice (n : ℕ) (p : Fin 3 → Fin n) : X :=
  fun i => 2*π*((p i).val:ℝ)/(n:ℝ)

private theorem lattice_axis {p q : Fin 3 → Fin n} {i : Fin 3}
    (h : (q i).val < (p i).val) :
    Real.sin (π/(n:ℝ)) ≤ chord (lattice n p) (lattice n q) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast lt_trans ((Nat.zero_le _).trans_lt h) (p i).isLt
  have he : 1 ≤ ((p i).val:ℝ) - ((q i).val:ℝ) := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast h
  have hl : ((p i).val:ℝ) - ((q i).val:ℝ) + 1 ≤ (n:ℝ) := by
    have hp : ((p i).val:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast (p i).isLt
    linarith only [hp,Nat.cast_nonneg (α:=ℝ) (q i).val]
  let a := (lattice n p i - lattice n q i)/2
  have ha : a = π * (((p i).val:ℝ) - ((q i).val:ℝ))/(n:ℝ) := by
    unfold a lattice
    ring
  have ha₀ : π/(n:ℝ) ≤ a := by
    rw [ha]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le he) hn.le
  have ha₁ : a + π/(n:ℝ) ≤ π := by
    rw [ha,← add_div,div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hl Real.pi_pos.le]
  refine le_trans ?_ ((le_abs_self _).trans (LocalAction.Torus.chord_coord_le _ _ i))
  have hd : -(π/2) ≤ π/(n:ℝ) := by linarith [Real.pi_pos,show 0 < π/(n:ℝ) by positivity]
  by_cases hs : a ≤ π/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two hd hs ha₀
  · rw [← Real.sin_pi_sub a]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two hd (by linarith) (by linarith)

theorem lattice_separation {p q : Fin 3 → Fin n} (hpq : p ≠ q) :
    Real.sin (π/(n:ℝ)) ≤ chord (lattice n p) (lattice n q) := by
  obtain ⟨i,h⟩ : ∃ i, p i ≠ q i := not_forall.mp (fun he => hpq (funext he))
  rcases lt_or_gt_of_ne (show (p i).val ≠ (q i).val from fun he => h (Fin.ext he)) with h|h
  · rw [chord_symm]
    exact lattice_axis h
  · exact lattice_axis h

/-- The negative two in the lower estimate is a rounding loss, uniform
in δ. It disappears in the leading asymptotic coefficient. -/
theorem lattice_size (hd : 0 < δ) (hu : δ ≤ π/6) :
    ∃ n : ℕ, π/δ-2 ≤ (n:ℝ) ∧ 0 < (n:ℝ) ∧ δ < Real.sin (π/(n:ℝ)) := by
  have h : 6 ≤ π/δ := (le_div_iff₀ hd).mpr (by linarith)
  let n := ⌊π/δ⌋₊ - 1
  have hn : (n:ℝ)+1 = (⌊π/δ⌋₊:ℝ) := by
    have hr : 1 ≤ ⌊π/δ⌋₊ := Nat.le_floor (by norm_num; linarith only [h])
    rw [show n = _ from rfl,Nat.cast_sub hr,Nat.cast_one,sub_add_cancel]
  have hlo : π/δ-2 ≤ (n:ℝ) := by linarith only [hn,Nat.lt_floor_add_one (π/δ)]
  have hup : (n:ℝ)+1 ≤ π/δ := hn.trans_le (Nat.floor_le (by positivity))
  have hn' : 5 ≤ (n:ℝ) := by
    have h6 : 6 ≤ ⌊π/δ⌋₊ := Nat.le_floor (by norm_num; exact h)
    have hh : (6:ℝ) ≤ (⌊π/δ⌋₊:ℝ) := by exact_mod_cast h6
    linarith only [hh,hn]
  have hnp : 0 < (n:ℝ) := by linarith
  refine ⟨n,hlo,hnp,?_⟩
  have hh : δ ≤ π / ((n:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ hd).mp hup
  apply hh.trans_lt
  apply lt_of_le_of_lt _ (Real.sin_gt_sub_cube (by positivity : 0 < π/(n:ℝ))
    ((div_le_one hnp).mpr (Real.pi_le_four.trans (by linarith only [hn']))))
  have hp : π^2*((n:ℝ)+1) ≤ 4*(n:ℝ)^2 := by
    have hh₀ : π^2 ≤ (4:ℝ)^2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    nlinarith only [mul_le_mul_of_nonneg_right hh₀ (by positivity : 0 ≤ (n:ℝ)+1),
      sq_nonneg ((n:ℝ)-5), hn']
  field_simp
  nlinarith only [hp]

#print axioms lattice_separation
#print axioms lattice_size
end ADM.Slice.Selector
