import Formal.ClockInterveneFrontierMatch

/-! Both the computational basis and the matched amplitudes probe the same entry, namely the assigned credit divided by the number of levels in the energy group. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X] (G : X → ℝ) (α : ℝ)
variable {s : ℝ} {u v : Duo X}

theorem same_entry (b : u.1 ∈ band G s)
    (a : ∀ r ∈ band G s, (detector G).E (r,r) u v =
      ((count G s:ℝ):ℂ)⁻¹ * ((count G s:ℝ):ℂ)⁻¹) :
    test G α u v = ((credit G α s / count G s : ℝ) : ℂ) := by
  have n : count G s ≠ 0 :=
    (count_pos G (show s ∈ spectrum G by rw [← (mem _ _ _).mp b]; exact member _ _)).ne'
  have z := ofReal_ne_zero.mpr n
  rw [matching,← sum_subset (subset_univ (band G s)) (by
    intro r _ d
    rw [off G r u v s ((mem _ _ _).mp b) d,mul_zero])]
  calc
    _ = ∑ _r ∈ band G s, (credit G α s:ℂ) *
        (((count G s:ℝ):ℂ)⁻¹ * ((count G s:ℝ):ℂ)⁻¹) :=
      sum_congr rfl fun r h => by rw [a r h,(mem _ _ _).mp h]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,ofReal_div]
      have q : ((band G s).card:ℂ) = (count G s:ℂ) := by simp [count]
      rw [q]
      field_simp

theorem aligned {i j : X} (a : i ∈ band G s) (b : j ∈ band G s) :
    (test G α (i,i) (j,j)).re = credit G α s / count G s := by
  rw [same_entry G α a (fun _ r => (entries G r a b).1),ofReal_re]

theorem basis_budget (n : 0 ≤ α) : diagonalLimit α (test G α) := by
  rintro ⟨i,j⟩
  by_cases e : G i = G j
  · have a := (mem G (G i) i).mpr rfl
    have b := (mem G (G i) j).mpr e.symm
    rw [same_entry G α a (fun _ r => (entries G r a b).2),ofReal_re,
      div_le_iff₀ (count_pos G (member G i)),mul_comm α]
    exact min_le_right _ _
  rw [one_shell G α _ _ (fun h => e h.1),zero_re]
  exact n

theorem saturation (a : s ∈ spectrum G) :
    (weight (component G s) (test G α)).re = count G s * credit G α s := by
  rw [block_weight]
  refine Eq.trans (b := ∑ _x ∈ band G s, ∑ _y ∈ band G s, credit G α s / count G s)
    (sum_congr rfl fun _ h => sum_congr rfl fun _ k => aligned G α k h) ?_
  have n := (count_pos G a).ne'
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  change count G s * (count G s * (credit G α s / count G s)) = _
  field_simp
end Frontier

end ClockNetwork.Intervene.Visibility
