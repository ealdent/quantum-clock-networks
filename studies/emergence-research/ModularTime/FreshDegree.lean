import ModularTime.PolicyExact

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {m n i k : ℕ} {x : H} {y : K}

/-- Orthogonality in the direct sum to every pair of shorter words. -/
def Fresh (A : Lab J H) (B : Lab J K) (i : ℕ) (x : H) (y : K) :=
  ∀ l : List J, l.length < i →
    ⟪applyWord A l A.g,x⟫_ℝ + ⟪applyWord B l B.g,y⟫_ℝ = 0

theorem Matches.prepend {u : H} {v : K} (d : Matches A B x u y v m)
    (l : List J) (h : l.length+n ≤ m) :
    Matches A B (applyWord A l x) u (applyWord B l y) v n := by
  induction l generalizing n with
  | nil => exact fun s hs => d s (by omega)
  | cons j l ih =>
    rw [List.length_cons] at h
    rw [applyWord,applyWord,LinearMap.comp_apply,LinearMap.comp_apply]
    exact (ih (n := n+1) (by omega)).reflect j le_rfl

theorem Moments.probe (d : Moments A B m) (r : List (J × Bool)) (l : List J) (i : ℕ)
    (h : l.length+i < m) (v : J × Bool × Bool) :
    ⟪applyWord A l A.g,terminal A v (piece A r i A.g)⟫_ℝ =
    ⟪applyWord B l B.g,terminal B v (piece B r i B.g)⟫_ℝ := by
  have e : Matches A B A.g A.g B.g B.g m := d
  have o := e.prepend l (n := i+1) (by omega)
  exact (o.flip.left r i le_rfl).flip.at_leaf le_rfl v

theorem Moments.fresh (hm : Moments A B m) (nm : n < m) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    (h : History n) (L : m-n ≤ i) :
    Fresh A B i (col A p i h) (col B p i h) := by
  intro l hl
  by_cases hi : i ≤ n
  · have eq := hm.exact nm a0 b0 p opt h L hi
    apply mul_left_cancel₀ (inv_ne_zero (weight_pos L hi).ne')
    change scale m n i * _ = scale m n i * (0:ℝ)
    rw [mul_add,mul_zero,← real_inner_smul_right,← real_inner_smul_right,
      eq.1,eq.2,inner_neg_right]
    rw [← sub_eq_add_neg]
    exact sub_eq_zero.mpr (hm.probe (itinerary p h) l (m-i) (by omega) (leaf p h))
  have v : (itinerary p h).length < i := by rw [itinerary_length]; omega
  simp only [col,part_high _ _ _ v,LinearMap.zero_apply,inner_zero_right,add_zero]


end ModularTime.Horizon

