import Formal.ClockSumCapacityTolerance

/-!
Resolve the integer part and a bounded offset separately. Each offset can be represented by a natural digit after shifting up by the same amount.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SumCapacity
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

open FiniteLadder
attribute [-instance] Fintype.decidablePiFintype
variable {u : Fin d → Z} {D L : ℕ}


theorem digit (g : OnGrid A D) (a : Ladder A B η) (c : 0 < D) (i : Fin d) :
    let m := ⌊(D:ℝ)*η⌋₊
    ∃ w : ℕ, w ≤ 2*m ∧ (D:ℝ)*A i + m = (D:ℝ)*i.val + w := by
  obtain ⟨v,h⟩ := g i
  have b : |(v:ℝ) - ↑(D*i.val)| < (D:ℝ)*η := by
    have u : (0:ℝ) < D := by exact_mod_cast c
    have e := mul_lt_mul_of_pos_left (a.near i).1 u
    rwa [← abs_of_pos u,← abs_mul,abs_of_pos u,mul_sub,h,FlatClock.first,← Nat.cast_mul] at e
  let m := ⌊(D:ℝ)*η⌋₊
  have l := b.trans (Nat.lt_floor_add_one _)
  obtain ⟨x,y⟩ := abs_lt.mp l
  have f : D*i.val < v+m+1 := by
    exact_mod_cast (show (↑(D*i.val):ℝ) < (v:ℝ)+m+1 by dsimp [m];linarith)
  have k : v < D*i.val+m+1 := by
    exact_mod_cast (show (v:ℝ) < (↑(D*i.val):ℝ)+m+1 by dsimp [m];linarith)
  change ∃ w : ℕ, w ≤ 2*m ∧ (D:ℝ)*A i + m = (D:ℝ)*i.val + w
  refine ⟨v + m - D*i.val,by omega,?_⟩
  rw [h,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add]
  exact_mod_cast (show v+m=D*i.val+(v+m-D*i.val) by omega)

theorem parts (w : Fin d → ℕ) (b : ∀ i, w i ≤ K) (x : Fin n → Fin d) :
    (∑ k, w (x k)) ∈ range (n*K+1) := by
  rw [mem_range, Nat.lt_succ_iff]
  simpa using sum_le_sum (s:=univ) (fun k _ => b (x k))

end ClockNetwork.SumCapacity
