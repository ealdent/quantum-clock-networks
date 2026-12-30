import ModularTime.BranchWord
import ModularTime.TreeOrthogonal

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {n : ℕ}
def col (A : Lab J H) (p : Policy J n) (i : ℕ) (h : History n) :=
  piece A (itinerary p h) i A.g

def combo (A : Lab J H) (p : Policy J n) (s : Finset ℕ) (a : ℕ → ℝ) (h : History n) :=
  ∑ i ∈ s, a i • col A p i h

def cost (n : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) :=
  ∑ i ∈ s, a i ^ 2 * mass n i

theorem bilinear {U : Type*} [Fintype U] (x y : ℕ → U → H)
    (s t : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ h, ⟪∑ i ∈ s, a i • x i h,∑ j ∈ t, b j • y j h⟫_ℝ) =
      ∑ i ∈ s, ∑ j ∈ t, a i * b j * ∑ h, ⟪x i h,y j h⟫_ℝ := by
  simp only [sum_inner,real_inner_smul_left]
  simp only [inner_sum,real_inner_smul_right,
    mul_assoc,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem orthogonal (hA : ‖A.g‖ = 1) (p : Policy J n) (s : Finset ℕ) (a : ℕ → ℝ) :
    (∑ h, ⟪combo A p s a h,combo A p s a h⟫_ℝ) = cost n s a := by
  unfold combo cost
  rw [bilinear]
  apply sum_congr rfl
  intro i hi
  change ∑ j ∈ s, a i * a j * dot A p i j A.g A.g = _
  rw [sum_eq_single_of_mem i hi]
  · simp [diagonal,real_inner_self_eq_norm_sq,hA,pow_two]
  · intro j _ ne
    simp [diagonal,Ne.symm ne]

def block (A : Lab J H) (p : Policy J n) (i j : ℕ) : ℝ :=
  ∑ h, ⟪col A p i h,terminal A (leaf p h) (col A p j h)⟫_ℝ

theorem block_sum (A : Lab J H) (p : Policy J n) (s t : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, a i * b j * block A p i j) =
      ∑ h, ⟪combo A p s a h,terminal A (leaf p h) (combo A p t b h)⟫_ℝ := by
  unfold block combo
  rw [← bilinear (col A p) (fun j h => terminal A (leaf p h) (col A p j h))]
  simp only [map_sum,map_smul]

theorem budget (hA : ‖A.g‖ = 1) (p : Policy J n) (s t : Finset ℕ) (a b : ℕ → ℝ) :
    |2*(∑ i ∈ s, ∑ j ∈ t, a i * b j * block A p i j)| ≤ cost n s a + cost n t b := by
  rw [block_sum,← orthogonal hA p,← orthogonal hA p,← Finset.sum_add_distrib,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro h _
  rw [← terminal_norm A (leaf p h) (combo A p t b h)]
  generalize combo A p s a h = x
  generalize terminal A (leaf p h) (combo A p t b h) = y
  rw [abs_le,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  constructor
  · linarith [norm_add_sq_real x y,sq_nonneg ‖x+y‖]
  · linarith [norm_sub_sq_real x y,sq_nonneg ‖x-y‖]


end ModularTime.Horizon

