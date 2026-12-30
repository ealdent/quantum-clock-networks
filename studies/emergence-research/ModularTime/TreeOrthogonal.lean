import ModularTime.TreeDegree

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}

/-- Fair binomial masses, including the zero tail. -/
def mass (n i : ℕ) : ℝ := n.choose i / (2:ℝ)^n

theorem mass_zero (n : ℕ) : mass (n+1) 0 = mass n 0 / 2 := by
  simp only [mass,pow_succ,Nat.choose_zero_right]
  ring

theorem mass_succ (n i : ℕ) :
    mass (n+1) (i+1) = (mass n (i+1) + mass n i)/2 := by
  simp only [mass,pow_succ,Nat.choose_succ_succ,Nat.cast_add]
  ring

variable {n : ℕ}
theorem fork (a : History (n+1) → ℝ) :
    ∑ h, a h = (∑ h, a (Fin.cons true h)) + (∑ h, a (Fin.cons false h)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) a,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

def dot (A : Lab J H) (p : Policy J n) (i j : ℕ) (x y : H) : ℝ :=
  ∑ h : History n, ⟪piece A (itinerary p h) i x,piece A (itinerary p h) j y⟫_ℝ

/-- Orthogonality of distinct degree columns and their exact common
mass. The child policies at each node can be completely different. -/
theorem diagonal (A : Lab J H) (p : Policy J n) (i j : ℕ) (x y : H) :
    dot A p i j x y = if i = j then mass n i * ⟪x,y⟫_ℝ else 0 := by
  induction p generalizing i j x y with
  | last =>
    cases i <;> cases j <;> simp [dot,itinerary,piece,mass]
  | @split n r b c l h =>
    unfold dot at l h ⊢
    rw [fork]
    cases i <;> cases j <;>
      simp only [itinerary,Fin.cons_zero,Fin.tail_cons,sign,if_true,if_false,
        Bool.false_eq_true,piece,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.add_apply,
        inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        Finset.sum_add_distrib,← Finset.mul_sum,l,h,preserve,
        Nat.succ_inj, Nat.zero_ne_add_one,Nat.succ_ne_zero,mass_succ,mass_zero]
    all_goals try split_ifs
    all_goals ring

end ModularTime.Horizon

