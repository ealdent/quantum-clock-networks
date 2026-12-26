import Formal.ClockInterveneFrontierScore

/-! Equal results can only occur within one common local energy. Contributions on the diagonal or on the coherent target entries are constant in each group. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X] (G : X → ℝ)

theorem only (r : X) (u v : Duo X) (e : (detector G).E (r,r) u v ≠ 0) :
    G r = G u.1 ∧ G r = G u.2 ∧ G r = G v.1 ∧ G r = G v.2 := by
  simp only [product_read,lina,maxLab,localTest,outer,mirror] at e
  refine ⟨?_,?_,?_,?_⟩ <;> by_contra h <;> simp [outside G h] at e

theorem one_shell (α : ℝ) : supported G (test G α) := by
  intro u v b
  rw [matching]
  refine sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_
  by_contra n
  obtain ⟨a,c,d,e⟩ := only G _ _ _ n
  exact b ⟨a.symm.trans c,d.symm.trans e,a.symm.trans d⟩

theorem accessible (α : ℝ) : Menu.accessible G G (test G α) := by
  constructor
  · exact fun u v e => one_shell G α u v (fun a => e a.2.2)
  exact fun u v e => one_shell G α u v
    (fun a => e (a.1.symm.trans (a.2.2.trans a.2.1)))

theorem conserving (α : ℝ) : Invariant (first G) (test G α) := by
  intro u v n
  apply one_shell G α u v
  rintro ⟨a,b,c⟩
  exact n (by simp only [first,sumLaw,← a,← b,c])

theorem off (r : X) (u v : Duo X) (s : ℝ) (a : G u.1 = s) (n : r ∉ band G s) :
    (detector G).E (r,r) u v = 0 := by
  by_contra d
  exact n ((mem _ _ _).mpr ((only G _ _ _ d).1.trans a))

theorem entries {r i j : X} {s : ℝ} (b : r ∈ band G s) (a : i ∈ band G s)
    (c : j ∈ band G s) :
    (detector G).E (r,r) (i,i) (j,j) = ((count G s:ℝ):ℂ)⁻¹ * ((count G s:ℝ):ℂ)⁻¹ ∧
    (detector G).E (r,r) (i,j) (i,j) = ((count G s:ℝ):ℂ)⁻¹ * ((count G s:ℝ):ℂ)⁻¹ := by
  simp only [product_read,lina,maxLab,localTest,outer,mirror,starRingEnd_self_apply]
  have m := flat G b a
  have n := flat G b c
  constructor
  · linear_combination (norm := ring) (basis G r j * conj (basis G r j)) * m +
      (((count G s:ℝ):ℂ)⁻¹) * n
  rw [m,mul_comm (conj _),n]
end Frontier

end ClockNetwork.Intervene.Visibility
