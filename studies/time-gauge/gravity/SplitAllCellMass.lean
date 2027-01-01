import SplitAllCellLift
import SplitAllCellRate

/-! # Retaining the kinetic reference and summing weighted cell coefficients -/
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

private theorem motion_long (x : CellSite j) :
    (motion j x).On fun l => l.length = 10 :=
  (Peak.kinetic_support _ x).mono fun _ h => h.1

private theorem curvature_short (x : CellSite j) :
    (curvature j x).On fun l => l.length ≠ 10 :=
  fun i hi _ => ((potential_degree x i hi).trans_lt (by decide : 8 < 10)).ne

private theorem combine_plus (U : Word j Slot → Grid.Op (CellSite j) Slot) (P Q : CellBlock j) :
    combine U (P.plus Q) = combine U P + combine U Q := by
  simp [combine,Block.plus,Finset.sum_disjSum]

private theorem retain_long (P : CellBlock j) (h : P.On fun l => l.length = 10) :
    combine (retain j) P = P.wick (Peak.F (W.index j)) := by
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : P.c i = 0
  · simp [he]
  rw [retain,if_pos (h i hi he)]

private theorem retain_short (P : CellBlock j) (h : P.On fun l => l.length ≠ 10) :
    combine (retain j) P = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases he : P.c i = 0
  · simp [he]
  rw [retain,if_neg (h i hi he),smul_zero]

/-- The filtered unit-site block is exactly the kinetic operator. -/
theorem retain_whole (j : ℕ) (x : CellSite j) :
    combine (retain j) (whole j x) = (expand (W.index j) kinetic x).wick (Peak.F (W.index j)) := by
  rw [whole,combine_plus,retain_long _ (motion_long x),retain_short _ (curvature_short x),add_zero]
  rfl

private theorem weighted_const (P : CellBlock j) (w : Word j Slot → ℝ) (a : ℝ)
    (h : P.On fun l => w l = a) : weighted P w = mass P * a := by
  rw [weighted,mass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : P.c i = 0
  · simp [he]
  rw [h i hi he]

private theorem unmarked_mass {B : ℝ} {x : CellSite j} (h : CellBounds B j x) :
    weighted (whole j x) (allowance j false) ≤ 2*B := by
  have hk : (motion j x).On fun l => allowance j false l = 1 :=
    (motion_long x).mono fun l hl => by simp [allowance,factor,freeWeight,hl]
  have hp : (curvature j x).On fun l => allowance j false l = (side j:ℝ) :=
    (curvature_short x).mono fun l hl => by simp [allowance,factor,freeWeight,hl]
  rw [whole,weighted_plus,weighted_const _ _ _ hk,weighted_const _ _ _ hp,mul_one]
  have hn : 0 < (side j:ℝ) := by positivity
  have he := (le_div_iff₀ hn).mp h.curvature_mass
  linarith [h.motion_mass]

private theorem marked_mass {B : ℝ} {x : CellSite j} (h : CellBounds B j x) (hB : 0 < B) :
    weighted (whole j x) (allowance j true) ≤ 2*B * (count (W.index j))⁻¹ := by
  have he : weighted (whole j x) (allowance j true) =
      (side j:ℝ) * weighted (whole j x) (damp j) := by
    simp only [weighted,Finset.mul_sum,allowance,factor,freeWeight,Bool.true_eq_false,
      false_and,if_false,if_true]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hc : 0 < count (W.index j) := by unfold count; positivity
  have hn : (side j:ℝ) ≤ count (W.index j) := by
    have h₁ : (1:ℝ) ≤ side j := by exact_mod_cast (show 1 ≤ side j by unfold side; omega)
    change (side j:ℝ) ≤ (side j:ℝ)^3
    simpa only [pow_one] using pow_le_pow_right₀ h₁ (show 1 ≤ 3 by decide)
  rw [he]
  calc
    _ ≤ (side j:ℝ) * (B / (count (W.index j))^2) :=
      mul_le_mul_of_nonneg_left h.damped_mass (by positivity)
    _ ≤ count (W.index j) * (B / (count (W.index j))^2) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = B * (count (W.index j))⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem product_mass {B : ℝ} (hB : 0 < B) (x : Fin k → CellSite j)
    (h : ∀ i, CellBounds B j (x i)) :
    (∏ i, weighted (whole j (x i)) (allowance j (marked x i))) ≤
      (2*B)^k * (1 / (count (W.index j))^(Pack.isolates x).card) := by
  calc
    _ ≤ ∏ i, (2*B) * (if i ∈ Pack.isolates x then (count (W.index j))⁻¹ else 1) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (allowance_nonneg _ _ _)
      intro i _
      by_cases hi : i ∈ Pack.isolates x
      · simpa only [marked,decide_eq_true hi,if_pos hi] using marked_mass (h i) hB
      simpa only [marked,decide_eq_false hi,if_neg hi,mul_one] using unmarked_mass (h i)
    _ = _ := by
      rw [Finset.prod_mul_distrib,Fintype.prod_ite_mem,Finset.prod_const,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin,inv_pow,one_div]

#print axioms retain_whole
#print axioms product_mass
end ADM.Split.Moment
