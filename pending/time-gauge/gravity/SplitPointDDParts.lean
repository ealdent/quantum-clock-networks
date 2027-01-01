import SplitPointDDFlow

/-! Weighted summation by parts with a rowwise translation symmetry. -/
noncomputable section
namespace ADM.Split.PointDD
open SplitLimit TorusSpace Finset SplitADM Repeat EvenNode ShiftFlow
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

/-- The field is unchanged by translations in direction i. -/
def ConstantAlong (i : I) (f : Cell n → ℝ) : Prop :=
  ∀ x y : Cell n, (∀ j : I, j ≠ i → x j = y j) → f x = f y

/-- Each projected momentum entry Pᵢⱼ is constant along its row direction i. -/
def RowInvariant (z : Raw n) : Prop :=
  ∀ i j, ConstantAlong i (fun x => momentumAt z x i j)

theorem RowInvariant.column (h : RowInvariant z) (i j : I) :
    ConstantAlong j (fun x => momentumAt z x i j) := by
  have hs : (fun x => momentumAt z x i j) = (fun x => momentumAt z x j i) := by
    funext x
    rw [momentumAt, momentumAt, add_comm]
  rw [hs]
  exact h j i

theorem invariant_general (p : ℝ) {v a b : Cell n → ℝ}
    (hv : Dispersion.Axial v) (ha : Dispersion.Axial a) (hb : Dispersion.Axial b)
    (t : ℝ) : RowInvariant (AxialData.general p v a b t) := by
  intro i j x y he
  simp only [AxialData.momentumAt_general]
  by_cases hi : i = 0
  · subst i
    fin_cases j <;> rfl
  have h0 := he 0 (Ne.symm hi)
  rw [hv x y h0, ha x y h0, hb x y h0]

theorem invariant_data (p : ℝ) {a b : Cell n → ℝ}
    (ha : Dispersion.Axial a) (hb : Dispersion.Axial b) (t : ℝ) :
    RowInvariant (AxialData.data p a b t) :=
  invariant_general p (AxialData.axial_transverse p ha hb) ha hb t

theorem ConstantAlong.product {i : I} {P : Cell n → ℝ} (hp : ConstantAlong i P)
    (f : Cell n → ℝ) : gridDiff n i r1 (P * f) = P * gridDiff n i r1 f := by
  funext x
  have hpos : P (x + rot n (arm i r1 n)) = P x := by
    apply hp
    intro j hj
    simp [rot, arm, hj.symm]
  have hneg : P (x + rot n (-arm i r1 n)) = P x := by
    apply hp
    intro j hj
    simp [rot, arm, hj.symm]
  simp only [diff_apply, Pi.mul_apply, hpos, hneg]
  ring

theorem diff_comm (i k : I) (f : Cell n → ℝ) :
    gridDiff n k r1 (gridDiff n i r1 f) = gridDiff n i r1 (gridDiff n k r1 f) := by
  funext x
  let a := rot n (arm k r1 n)
  let b := rot n (-arm k r1 n)
  let c := rot n (arm i r1 n)
  let d := rot n (-arm i r1 n)
  simp only [diff_apply]
  rw [add_right_comm x a c, add_right_comm x a d, add_right_comm x b c,
    add_right_comm x b d]
  ring

theorem ConstantAlong.parts {i : I} {P : Cell n → ℝ} (hp : ConstantAlong i P)
    (k : I) (u v : Cell n → ℝ) :
    mean n (P * (u * gridDiff n k r1 (gridDiff n i r1 v) +
      gridDiff n i r1 u * gridDiff n k r1 v)) = 0 := by
  rw [diff_comm, mul_add, ← mul_assoc, ← mul_assoc, map_add, mean_gridDiff,
    hp.product, neg_add_cancel]

#print axioms ConstantAlong
#print axioms RowInvariant
#print axioms RowInvariant.column
#print axioms invariant_general
#print axioms invariant_data
#print axioms ConstantAlong.product
#print axioms diff_comm
#print axioms ConstantAlong.parts
end ADM.Split.PointDD
