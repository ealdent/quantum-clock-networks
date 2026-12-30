import ModularTime.PathTop

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {m n : ℕ}

theorem align (a : ℝ) (ha : a ≠ 0) (x y z : H) {c d : ℝ} (e : |d| = 1)
    (u : a • x = c • z) (v : a • y = d • z) : x = (c*d) • y := by
  have dd : d*d = 1 := by rw [← sq,← sq_abs,e,one_pow]
  apply smul_right_injective H ha
  change a • x = a • (c*d) • y
  rw [smul_comm a (c*d),u,v,smul_smul,mul_assoc,dd,mul_one]

theorem Moments.aligned (hm : Moments A B m) (nm : n < m)
    (mn : m-n ≤ n) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    {h h' : History n} (e : route p h = route p h') :
    raw A (itinerary p h).reverse (m-n) =
       (endpoint p h * endpoint p h') • raw A (itinerary p h').reverse (m-n) ∧
    raw B (itinerary p h).reverse (m-n) =
       (endpoint p h * endpoint p h') • raw B (itinerary p h').reverse (m-n) := by
  have f := hm.bottom nm mn a0 b0 p opt h
  have g := hm.bottom nm mn a0 b0 p opt h'
  rw [e] at f
  exact ⟨align _ (scale_pos le_rfl mn).ne' _ _ _ (endpoint_abs p h') f.1 g.1,
    align _ (scale_pos le_rfl mn).ne' _ _ _ (endpoint_abs p h') f.2 g.2⟩

theorem Moments.rigidity (hm : Moments A B m) (nm : n < m)
    (mn : m-n < n) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    {h h' : History n} (e : route p h = route p h') :
    ∃ b, ∀ a ∈ agreement (itinerary p h).reverse (itinerary p h').reverse, a = b := by
  have t := hm.trail nm a0 b0 p opt h
  have t' := hm.trail nm a0 b0 p opt h'
  have d := hm.aligned nm mn.le a0 b0 p opt e
  have f := mixed_formula a0 b0 t t' (congrArg Prod.fst e) le_rfl
  have l : (itinerary p h).reverse.length = (itinerary p h').reverse.length := by
    simp only [List.length_reverse,itinerary_length]
  apply uniform_of_max _ (m-n) (by omega)
  · rwa [agreement_length l,List.length_reverse,itinerary_length]
  rw [agreement_length l,l,← f,← mixed_diagonal a0 b0 t' le_rfl]
  have z : 0 ≤ mixed A B (itinerary p h').reverse (itinerary p h').reverse (m-n) := by
    rw [mixed_diagonal a0 b0 t' le_rfl]
    positivity
  rw [mixed,d.1,d.2,real_inner_smul_left,real_inner_smul_left,← mul_add,mul_div_assoc,
    abs_mul,abs_mul,endpoint_abs,endpoint_abs,one_mul,one_mul]
  exact abs_of_nonneg z


end ModularTime.Horizon

