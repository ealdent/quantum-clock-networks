import Formal.ClockInterveneMenuCalibration
import Formal.ClockInterveneMenuSeparated

/-! Among stationary explanations with separate inputs the closest agreement table is obtained by removing the two sources’ energy coherence separately. It is the orthogonal projection also against every quiet explanation. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable (L : Laws A B C D)
variable {ρ : Table (A × B)} {τ : Table (C × D)}

def baseline (ρ : Table (A × B)) (τ : Table (C × D)) :=
  arrange (tensor (cut L.clocks ρ) (cut L.meters τ))

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem admitted (r : State ρ) (s : State τ) :
    State (baseline L ρ τ) ∧ separateInputs (baseline L ρ τ) ∧
    Invariant (sumLaw L.firstSite L.secondSite) (baseline L ρ τ) := by
  have t := cut_state L.clocks r
  have u := cut_state L.meters s
  exact ⟨arrange_state (tensor_state t u),⟨_,_,t,u,rfl⟩,
    (reorder L _).mpr (tensor_fixed (fixed _ _) (fixed _ _))⟩

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem shadow (ρ : Table (A × B)) (τ : Table (C × D)) (x y : Lab A B C D) :
    view L.firstSite L.secondSite (baseline L ρ τ) x y =
    if L.clocks (order x).1 = L.clocks (order y).1 then
      view L.firstSite L.secondSite (arrange (tensor ρ τ)) x y else 0 := by
  rw [shown,shown]
  by_cases a : L.firstSite x.1 = L.firstSite y.1 ∧ L.secondSite x.2 = L.secondSite y.2
  · rw [if_pos a,if_pos a]
    by_cases h : L.clocks (order x).1 = L.clocks (order y).1
    · have b : L.meters (order x).2 = L.meters (order y).2 :=
        by linarith only [L.total (x := x) (y := y) a,h]
      simp only [baseline,arrange,tensor,withProgram,cut,h,b,if_true]
    simp only [baseline,arrange,tensor,withProgram,cut,h,if_false,zero_mul]
  rw [if_neg a,if_neg a,ite_self]

theorem orthogonal (r : State ρ) (s : State τ)
    {S : Table (Lab A B C D)} (u : State S) (h : quiet L S) :
    discrepancy L.firstSite L.secondSite (arrange (tensor ρ τ)) S =
    discrepancy L.firstSite L.secondSite (arrange (tensor ρ τ)) (baseline L ρ τ) +
    discrepancy L.firstSite L.secondSite (baseline L ρ τ) S := by
  have t := arrange_state (tensor_state r s)
  have z := (admitted L r s).1
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  rw [mul_add,← euclidean _ _ t u,← euclidean _ _ t z,← euclidean _ _ z u,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [Pi.sub_apply,shadow]
  split
  · simp
  next ne =>
    have b : view L.firstSite L.secondSite S x y = 0 := by
      rw [shown,h x y ne,ite_self]
    simp [b]
end Menu

end ClockNetwork.Intervene.Visibility
