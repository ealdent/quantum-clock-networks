import Formal.ClockInterveneFrontierNull

/-! Construct a local orthonormal Fourier basis separately in each energy space, including singletons. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X] (G : X → ℝ)

abbrev group (s : ℝ) := {x : X // x ∈ band G s}

def basis (i j : X) : ℂ :=
  if b : j ∈ band G (G i) then
    Menu.basisFor (group G (G i)) ⟨i,(mem _ _ _).mpr rfl⟩ ⟨j,b⟩
  else 0

theorem inside {s : ℝ} {i j : X} (a : i ∈ band G s) (b : j ∈ band G s) :
    basis G i j = Menu.basisFor (group G s) ⟨i,a⟩ ⟨j,b⟩ := by
  obtain rfl := (mem _ _ _).mp a
  rw [basis,dif_pos b]

theorem outside {i j : X} (n : G i ≠ G j) : basis G i j = 0 := by
  rw [basis,dif_neg (mt (mem _ _ _).mp (Ne.symm n))]

theorem flat {s : ℝ} {i j : X} (a : i ∈ band G s) (b : j ∈ band G s) :
    basis G i j * conj (basis G i j) = ((count G s:ℝ):ℂ)⁻¹ := by
  rw [inside G a b,Menu.flatFor]
  simp [group,count,Fintype.card_coe]

theorem reflection (i j : X) : basis G i j = basis G j i := by
  by_cases h : G i = G j
  · have a := (mem G (G i) i).mpr rfl
    have b := (mem G (G i) j).mpr h.symm
    rw [inside G a b,inside G b a]
    simp only [Menu.basisFor,Bridge.port,Renew.fourier]
    rw [Ladder.reflect]
  rw [outside G h,outside G (Ne.symm h)]

theorem rows (i j : X) : ∑ t, basis G i t * conj (basis G j t) = diagOne i j := by
  by_cases h : G i = G j
  · have a := (mem G (G i) i).mpr rfl
    have b := (mem G (G i) j).mpr h.symm
    haveI : Nonempty (group G (G i)) := ⟨⟨i,a⟩⟩
    have z := (Menu.frameFor (group G (G i))).rows ⟨i,a⟩ ⟨j,b⟩
    rw [← sum_subset (subset_univ (band G (G i))) (by
      intro t _ n
      rw [outside G (Ne.symm (mt (mem _ _ _).mpr n)),zero_mul])]
    rw [← sum_attach]
    simp only [inside G a (Subtype.property _),inside G b (Subtype.property _)]
    simpa only [diagOne,Subtype.mk.injEq] using z
  rw [diagOne,if_neg (mt (congrArg G) h)]
  apply sum_eq_zero
  intro t _
  by_cases p : G i = G t
  · rw [outside G (show G j ≠ G t from fun q => h (p.trans q.symm)),map_zero,mul_zero]
  rw [outside G p,zero_mul]

theorem frame : Renew.Frame (basis G) := by
  refine ⟨rows G,fun i j => ?_⟩
  rw [← rows G]
  exact sum_congr rfl fun t _ => by rw [reflection G t i,reflection G t j]
end Frontier

end ClockNetwork.Intervene.Visibility
