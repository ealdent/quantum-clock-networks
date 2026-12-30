import ModularTime.PathKernel

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {i j m n : ℕ} {p : Policy J n}

theorem terminal_inner (A : Lab J H) (v : J × Bool × Bool) (x y : H) :
    ⟪terminal A v x,terminal A v y⟫_ℝ = ⟪x,y⟫_ℝ := by
  obtain ⟨a,b,c⟩ := v
  cases b <;> cases c <;> simp [terminal,sign,preserve]

theorem Moments.low (d : Moments A B m) (p : Policy J n) (h : History n)
    (e : i+j ≤ m) :
    ⟪col A p i h,col A p j h⟫_ℝ = ⟪col B p i h,col B p j h⟫_ℝ := by
  have k : Matches A B A.g A.g B.g B.g m := d
  have u := k.left (itinerary p h) i e
  exact (u.flip.left (itinerary p h) j (n := 0) le_rfl).flip [] le_rfl

theorem scale_pos (l : m-n ≤ i) (hi : i ≤ n) : 0 < scale m n i :=
  inv_pos.mpr (weight_pos l hi)

theorem Moments.full_gram (hm : Moments A B m) (nm : n < m) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    (h : History n) (hi : i ≤ n) (hj : j ≤ n) :
    ⟪col A p i h,col A p j h⟫_ℝ = ⟪col B p i h,col B p j h⟫_ℝ := by
  by_cases u : i+j ≤ m
  · exact hm.low p h u
  have ei := hm.exact nm a0 b0 p opt h (by omega) hi
  have ej := hm.exact nm a0 b0 p opt h (by omega) hj
  apply mul_left_cancel₀ (scale_pos (show m-n ≤ j by omega) hj).ne'
  rw [← real_inner_smul_right,← real_inner_smul_right]
  apply mul_left_cancel₀ (scale_pos (show m-n ≤ i by omega) hi).ne'
  rw [← real_inner_smul_left,
    ← real_inner_smul_left,ei.1,ej.1,ei.2,ej.2,inner_neg_left,inner_neg_right,neg_neg,
    terminal_inner,terminal_inner]
  exact hm.low p h (by omega)

/-- At exact optimum the two devices have identical prefix laws on this policy. -/
theorem Moments.prefix_law (hm : Moments A B m) (nm : n < m) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    (h : History n) :
    ‖output A (itinerary p h) A.g‖^2 = ‖output B (itinerary p h) B.g‖^2 := by
  rw [← decompose_tree,← decompose_tree,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [mem_range,Nat.lt_succ_iff] at hi hj
  exact hm.full_gram nm a0 b0 p opt h hj hi


end ModularTime.Horizon

