import Formal.ClockInterveneMenuContrast

/-! A stationary fit with separate inputs is closest also in maximum per-cell error. The optimal obstruction can be scored from a button pair and its simultaneous reverse. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable {H : A → ℝ} {K : B → ℝ}

theorem stable_pair (Q : A × B → ℝ) (f g : Panel H K → ℝ) (p : Panel H K) :
    |residual Q f p - residual Q g p| ≤
    max |f p - g p| |f (flip p) - g (flip p)| := by
  let m := max |f p - g p| |f (flip p) - g (flip p)|
  obtain ⟨a,b⟩ := abs_le.mp (show |f p - g p| ≤ m from le_max_left _ _)
  obtain ⟨c,d⟩ := abs_le.mp (show |f (flip p) - g (flip p)| ≤ m from le_max_right _ _)
  change _ ≤ m
  simp only [residual,pairContrast]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

variable (L : Laws A B C D)

def clockPart (z : Lab A B C D) := L.clocks (order z).1

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable {ρ : Table (A × B)} {τ : Table (C × D)}
abbrev Settings := Panel L.firstSite L.secondSite
abbrev rates := table L.firstSite L.secondSite

theorem contrast_value (r : State ρ) (s : State τ) (p : Settings L) :
    residual (clockPart L) (rates L (arrange (tensor ρ τ))) p =
    rates L (arrange (tensor ρ τ)) p - rates L (baseline L ρ τ) p := by
  have t := arrange_state (tensor_state r s)
  have a : view L.firstSite L.secondSite (cut (clockPart L) (arrange (tensor ρ τ))) =
      view L.firstSite L.secondSite (baseline L ρ τ) := by
    funext x y
    rw [shadow,shown,shown]
    unfold cut clockPart
    split_ifs <;> rfl
  have z := necessary (sufficient a) p.1 p.2
  rw [exactly _ t]
  exact congrArg (_ - ·) z

theorem two_cells (r : State ρ) (s : State τ) {S : Table (Lab A B C D)} (u : State S)
    (q : quiet L S) (p : Settings L) :
    let f := rates L (arrange (tensor ρ τ))
    let g := rates L S
    |f p - rates L (baseline L ρ τ) p| ≤ max |f p - g p| |f (flip p) - g (flip p)| := by
  have t := stable_pair (clockPart L) (rates L (arrange (tensor ρ τ))) (rates L S) p
  have b : residual (clockPart L) (rates L S) p = 0 := constant_on (clockPart L) u q p
  rw [contrast_value L r s,b,sub_zero] at t
  exact t

theorem minimax (r : State ρ) (s : State τ) (ε : ℝ) :
    (∃ S, State S ∧ separateInputs S ∧ Invariant (sumLaw L.firstSite L.secondSite) S ∧
      within L.firstSite L.secondSite (arrange (tensor ρ τ)) S ε) ↔
    within L.firstSite L.secondSite (arrange (tensor ρ τ)) (baseline L ρ τ) ε := by
  constructor
  · rintro ⟨S,u,i,z,b⟩ p q
    exact (two_cells L r s u (product_quiet L i z) (p,q)).trans
      (max_le (b p q) (b _ _))
  intro a
  obtain ⟨t,i,v⟩ := admitted L r s
  exact ⟨_,t,i,v,a⟩
end Menu

end ClockNetwork.Intervene.Visibility
