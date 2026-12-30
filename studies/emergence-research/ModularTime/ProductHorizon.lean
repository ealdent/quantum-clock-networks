import ModularTime.ScheduleCount

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {m n : ℕ}

/-- Product of yes projections, leftmost operation applied last. -/
def productWord (A : Lab J H) : List J → H → H
  | [], x => x
  | a::l, x => A.P a (productWord A l x)

def Products (A : Lab J H) (B : Lab J K) (m : ℕ) : Prop :=
  ∀ l : List J, l.length ≤ m →
    ⟪A.g,productWord A l A.g⟫_ℝ = ⟪B.g,productWord B l B.g⟫_ℝ

theorem reflection_expansion (l : List J) (x : H) (y : K)
    (d : ∀ t : List J, t.length ≤ l.length →
      ⟪x,productWord A t A.g⟫_ℝ = ⟪y,productWord B t B.g⟫_ℝ) :
    ⟪x,applyWord A l A.g⟫_ℝ = ⟪y,applyWord B l B.g⟫_ℝ := by
  induction l generalizing x y with
  | nil => exact d [] le_rfl
  | cons a l ih =>
    rw [applyWord,applyWord,LinearMap.comp_apply,LinearMap.comp_apply,← refl_sym,← refl_sym]
    apply ih
    intro t ht
    have h := d (a::t) (by simp; omega)
    rw [productWord,productWord] at h
    rw [refl_apply,refl_apply,inner_sub_left,inner_sub_left,real_inner_smul_left,
      real_inner_smul_left,A.sym,B.sym,h,d t (by simp; omega)]

theorem Products.moments (d : Products A B m) : Moments A B m :=
  fun l h => reflection_expansion l _ _ (fun t ht => d t (ht.trans h))

theorem Products.bound (d : Products A B m) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) : variation A B p ≤ limit m n :=
  d.moments.adaptive a0 b0 p

theorem Products.cost (d : Products A B m) (nm : n+1 < m)
    (mn : m < 2*(n+1)) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J (n+1)) (opt : variation A B p = limit m (n+1)) :
    2^n ≤ schedules p :=
  d.moments.schedule_count nm mn a0 b0 p opt

theorem Products.boundary (n : ℕ) (v : 0 < n) (d : Products A B (2*n))
    (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1) (p : Policy J n) :
    variation A B p ≤ 1 / (2:ℝ)^n := by
  rw [← first_visible v]
  exact d.bound a0 b0 p


end ModularTime.Horizon

