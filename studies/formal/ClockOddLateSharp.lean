import Formal.ClockOddLateLevels

/-!
The upper bound 2d minus one on the onset order is sharp in every dimension above one. All d levels are distinct and occupied, in a fixed interval of width two.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First)
open UnitaryClock (Model)
open Filter Topology
variable {X : Type} [Fintype X] {p q f g c r : X → ℝ}
variable {d m k n j : ℕ} {t a b : ℝ}

def grid (d : ℕ) (i : Fin d) := ((i.val : ℝ)+1)/d

theorem available (a : 2 ≤ d) :
    ∃ p f : Fin d → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ UnitaryClock.Levels f ∧
      Function.Injective f ∧ First p (OddLag.center p f) (d-1) ∧
      ∀ i, |OddLag.center p f i| = grid d i := by
  have g : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  haveI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  apply design (by rw [Fintype.card_fin];omega) (by omega)
  · intro i
    unfold grid
    positivity
  · intro i
    rw [grid,div_le_one g]
    exact_mod_cast i.isLt
  intro i j h
  apply Fin.ext
  rw [grid,grid,div_left_inj' g.ne',add_left_inj] at h
  exact_mod_cast h

theorem sharp (a : 2 ≤ d) :
    ∃ (U : Mat (Fin d)) (C : Model U) (x : Fin d → ℂ), dot x x = 1 ∧
      Function.Injective C.F ∧ (∀ i, 0 < OddLag.weight C x i) ∧
      First (OddLag.weight C x) (OddFlip.levels C x) (d-1) ∧
      ∃ b > (0:ℝ), Tendsto (fun t : ℝ => (OddScore.score C x 1 1 t - 1/2) / t^(2*d-1))
        (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨p,f,b,w,v,j,k,_⟩ := available a
  let C := OddFlip.diagonal v
  let x := OddFlip.vector p
  have n (i) := (b i).le
  have u : OddLag.weight C x = p := OddFlip.probability v n
  have e : dot x x = 1 := OddFlip.unit n w
  have h : First (OddLag.weight C x) (OddLag.center (OddLag.weight C x) C.F) (d-1) := by
    rw [u]
    exact k
  refine ⟨_,C,x,e,j,by rw [u];exact b,h,?_⟩
  rw [show 2*d-1 = 2*(d-1)+1 by omega]
  exact ⟨_,mul_pos (OddScore.positive h) (sub_pos.mpr
    (OddPower.strict (k:=d-1) (by omega) zero_lt_one zero_lt_one)),
    OddScore.limit e h zero_lt_one zero_lt_one⟩

end ClockNetwork.OddLate
