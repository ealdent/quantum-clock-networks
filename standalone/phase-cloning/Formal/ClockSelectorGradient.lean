import Formal.ClockSelectorPath

/-!
A lower bound by the ordinary path energy, plus the costs
of forbidden strings and out-of-mode states. Both end columns
of each exchange are counted in its squared residual.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

def slope (a : Cut m → ℂ) (i : Fin m) := a i.castSucc - a i.succ
def strain (a : Cut m → ℂ) := weight (slope a)

theorem two_entries (a : Cut m → ℂ) (i : Fin m) :
    Complex.normSq (a i.castSucc) + Complex.normSq (a i.succ) ≤ weight a := by
  let s := ({i.castSucc,i.succ} : Finset (Cut m))
  have e : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have p : ∑ j ∈ s, Complex.normSq (a j) =
      Complex.normSq (a i.castSucc) + Complex.normSq (a i.succ) := by
    simp [s,e]
  rw [← p]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Complex.normSq_nonneg _)

variable (C : Family Bool Y) (u : ArraySpace m Y → ℂ)

theorem two_sides (i : Fin m) :
    profile C ((move C i).act u) i.castSucc = slope (profile C u) i ∧
    profile C ((move C i).act u) i.succ = -slope (profile C u) i := by
  refine ⟨bond_component C i u,?_⟩
  change dot (string C (before i.succ)) ((move C i).act u) = -(_ - _)
  rw [Test.adj,move_back,if_pos (at_end _),backward_edge,dot_sub_l,neg_sub]
  rfl

theorem pays (i : Fin m) :
    Complex.normSq (slope (profile C u) i) ≤ (1/2:ℝ) * (move C i).cost u := by
  have k := (two_entries (profile C ((move C i).act u)) i).trans
    ((track C m).bessel ((move C i).act u))
  rw [(two_sides C u i).1,(two_sides C u i).2,Complex.normSq_neg] at k
  change _ ≤ (1/2:ℝ) * weight ((move C i).act u)
  linarith only [k]

theorem ground_bound : restCost C u + strain (profile C u) ≤ loss C u := by
  rw [loss,mul_sum,strain,weight]
  exact add_le_add le_rfl (sum_le_sum fun i _ => pays C u i)

theorem coercive :
    weight u - weight (profile C u) + strain (profile C u) ≤ loss C u := by
  linarith only [away C u,ground_bound C u]

end ClockNetwork.Selection
