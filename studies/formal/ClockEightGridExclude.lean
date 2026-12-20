import Formal.ClockEightGridSearch

/-!
Every physical grid in the small displacement range has an integer description in the rejected set.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EightGrid
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open FiniteLadder (OnGrid)
open GridRadius (code)


theorem digit {v : Fin 8 → ℤ} (b : Fits v 2) (i : Fin 8) :
    ∃ a : Fin 5, (a.val:ℤ) = v i+2 := by
  have g := abs_le.mp (b i)
  exact ⟨⟨(v i+2).toNat,by omega⟩,by simp; omega⟩

theorem exclude {v : Fin 8 → ℤ} (a : Valid (label 4 v)) (e : Ends v) (b : Fits v 2) : False := by
  choose w h using digit b
  have m : small (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) = label 4 v := by
    funext i
    fin_cases i
    · simp [small,label,e 0 (by decide)]
    · change (((w 1).val+2 : ℕ):ℤ) = 4*1+v 1
      push_cast
      rw [h]
      ring
    · change (((w 2).val+6 : ℕ):ℤ) = 4*2+v 2
      push_cast
      rw [h]
      ring
    · change (((w 3).val+10 : ℕ):ℤ) = 4*3+v 3
      push_cast
      rw [h]
      ring
    · change (((w 4).val+14 : ℕ):ℤ) = 4*4+v 4
      push_cast
      rw [h]
      ring
    · change (((w 5).val+18 : ℕ):ℤ) = 4*5+v 5
      push_cast
      rw [h]
      ring
    · change (((w 6).val+22 : ℕ):ℤ) = 4*6+v 6
      push_cast
      rw [h]
      ring
    · change (28:ℤ) = 4*7+v 7
      rw [e 7 (by decide)]
      norm_num
  exact obstruction _ _ _ _ _ _ (m.symm ▸ checks a)

theorem coarse_needed (s : Supports 8 2 η 4) : 3 < 4*η := by
  obtain ⟨p,A,B,a,g,_,y⟩ := s
  obtain ⟨v,rfl⟩ := GridRadius.represent p g
  have z := valid p a.first ((TwoRead.three (by decide) a).mp y)
  by_contra! l
  apply exclude z (GridRadius.fixed p a)
  intro i
  have u := GridRadius.size p a i
  norm_num at u
  have t : |v i| < (3:ℤ) := by exact_mod_cast u.trans_le l
  omega

end ClockNetwork.EightGrid
