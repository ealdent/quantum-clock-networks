import Formal.ClockChallengePair

/-!
Choose a gap with probability proportional to its variation bound.
The resulting mean error is the operational loss in the finite test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

variable [Nonempty Z] (L : Z → Link H P)

theorem total_pos : 0 < Storage.bill L :=
  sum_pos (fun j _ => factor_pos (L j)) univ_nonempty

def prior (i : Z) := (L i).factor / Storage.bill L

theorem positive (i : Z) : 0 < prior L i := div_pos (factor_pos _) (total_pos L)
theorem normalized : ∑ i, prior L i = 1 := by
  rw [show ∑ i, prior L i = Storage.bill L / Storage.bill L from
    (sum_div _ _ _).symm,div_self (total_pos L).ne']

namespace Reader
variable (D : Reader H Y)
def score (L : Z → Link H P) := ∑ j, prior L j * D.pair (L j)

theorem bounded {ε : ℝ} (p : ∀ j, D.pair (L j) ≤ ε) : D.score L ≤ ε := by
  have k := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (p i) (positive L i).le
  rwa [← sum_mul,normalized,one_mul] at k

theorem score_iv (b : Sharp P) : D.score L ∈ Set.Icc 0 1 :=
  ⟨sum_nonneg fun i _ => mul_nonneg (positive L i).le (D.pair_iv (L i) b).1,
   D.bounded L fun i => (D.pair_iv (L i) b).2⟩

theorem calibration (b : Sharp P) {ε : ℝ} (e : accurate P D.r D.T ε) :
    D.score L ≤ ε := D.bounded L fun j => D.pair_le (L j) b e
end Reader

end ClockNetwork.Challenge
