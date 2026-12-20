import Formal.ClockAlternatingSumTriples

/-!
The 276 distinct subsets in this one family already require at least 46 grid steps of displacement. The proof uses integer interval arithmetic and no numerical rank test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.AlternatingSum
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

open SumCapacity (Can Alphabet word)
open GridRadius (Hidden Feasible Best Fits)
attribute [-instance] Fintype.decidablePiFintype
variable {v : Fin d → ℤ} {R D : ℕ} {u : Fin d → Z}
variable {S : Finset (I → Z)} {X Y : I → Z}
variable {P Q : Finset (Fin d)} {U : Matrix Z I ℂ} {V : Matrix I Z ℂ}

variable {A₀ A₁ : I → Fin d}


theorem certificate : (choices.image triple).card = 276 := by
  rw [card_image_of_injOn,number]
  intro a i b j e
  obtain ⟨p,q,h,g,_⟩ := sorted i
  obtain ⟨x,y,s,t,_⟩ := sorted j
  obtain ⟨u,v⟩ := increasing p q x y e
  have m : a.fst = b.fst := h.symm.trans ((congrArg Fin.val u).trans s)
  have n : a.snd = b.snd := g.symm.trans ((congrArg Fin.val v).trans t)
  exact Sigma.ext m (heq_of_eq n)

theorem radius48 (a : Feasible 48 3 R) : 46 ≤ R := by
  have b := count (by decide) (by decide) a (choices.image triple) 69 (by
    intro P h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact size m)
  rw [certificate] at b
  omega

theorem grid48 (g : CompactGrid.Supports 48 3 η D) : 46 < (D:ℝ)*η := by
  obtain ⟨R,h,b⟩ := GridRadius.extract (by decide) (by decide) g
  exact lt_of_le_of_lt (by exact_mod_cast radius48 h) b

theorem fine48 (g : CompactGrid.Supports 48 3 (1/1000) D) : 46001 ≤ D := by
  have m : (46000:ℝ) < D := by linarith only [grid48 g]
  exact Nat.succ_le_of_lt (by exact_mod_cast m)

end ClockNetwork.AlternatingSum
