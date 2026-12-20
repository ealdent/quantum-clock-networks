import Formal.ClockQuadraticLadderCeiling

/-!
An independent mixture of delays, readout effects and common offsets still has to respect the same purity bound at one underlying date.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.QuadraticLadder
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

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}


theorem lottery (u : 2*radius d < D) (p : 0 < r) (q : r ≤ d) (s v w : J → ℝ)
    (a : ∀ j, 0 ≤ w j) (b : ∑ j, w j = 1) (c : ℝ)
    (T : J → Operator (Site d × Site d)) (e : ∀ j, Effect (T j)) :
    let F := Freq d D
    let z := (1+bound d r)/2
    ∃ t ∈ Set.Ico c (c+EpochPeriod.length D),
      EpochPeriod.both w T F (band d r) v s t ≤ z ∧
      ∃ f, ExchangeRead.chance w T F (band d r) (fun j => t+v j) s f ≤ z := by
  have h := BandClock.source p q
  obtain ⟨y,g,_⟩ := package (p.trans_le q) u (lt_add_one (size d D))
  have x : EpochPeriod.trade h (Freq d D) w s ≤ (1+bound d r)/2 := by
    calc
      _ ≤ ∑ j, w j * ((1+bound d r)/2) := by
        apply sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (a j)
        rw [value u p q]
        exact div_le_div_of_nonneg_right (add_le_add_left (contrast p q _ _) 1) (by norm_num)
      _ = _ := by rw [← sum_mul,b,one_mul]
  obtain ⟨t,z,f,i,k⟩ := EpochPeriod.lottery (EpochPeriod.menu y g) (by omega)
    (Nat.succ_pos _) h e a v s c
  exact ⟨t,z,f.trans x,i,k.trans x⟩

end ClockNetwork.QuadraticLadder
