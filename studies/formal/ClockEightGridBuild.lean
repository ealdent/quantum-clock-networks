import Formal.ClockEightGridLabels

/-!
A certificate on a grid of any spacing. It allows offsets larger than half a step when the actual labels are strictly ordered.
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


theorem weak (p : 0 < D) (a : Valid (label D v)) : Weak (code D v) := by
  have both (i j k l : Fin d) (g : i < j) (h : k < l)
      (t : code D v i + code D v j = code D v k + code D v l) :
      ({i,j} : Finset (Fin d)) = {k,l} := by
    have e := a.2 i j k l g h ((sum p i j k l).mp t)
    subst k
    rw [(order p a).injective (add_left_cancel t)]
  intro i j k l x y t
  rcases lt_or_gt_of_ne x with b|b <;> rcases lt_or_gt_of_ne y with c|c
  · exact both _ _ _ _ b c t
  · rw [pair_comm k]
    exact both _ _ _ _ b c (t.trans (add_comm _ _))
  · rw [pair_comm i]
    exact both _ _ _ _ b c ((add_comm _ _).trans t)
  rw [pair_comm i,pair_comm k]
  exact both _ _ _ _ b c ((add_comm _ _).trans (t.trans (add_comm _ _)))

theorem build (q : 2 < d) (p : 0 < D) (b : Fits v R) (e : Ends v)
    (a : Valid (label D v)) (t : (R:ℝ) < D*η) : Supports d 2 η D := by
  let o : Fin d := ⟨0,by omega⟩
  let z : Fin d := ⟨d-1,by omega⟩
  have l : o.val = 0 := rfl
  have u : z.val+1 = d := by dsimp [z]; omega
  have h := complement (order p a) l u (by simp [code,e o (.inl l),l])
    (by simp [code,e z (.inr u)]) (δ:=η) (fun i =>
      (GridRadius.shifted b p i).trans_lt ((div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm η])))
  have m := GridRadius.mesh p h
  exact ⟨p,_,_,h,m,CompactGrid.partner h m,(TwoRead.three q h).mpr (weak p a)⟩

end ClockNetwork.EightGrid
