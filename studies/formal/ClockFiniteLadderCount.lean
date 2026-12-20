import Formal.ClockFiniteLadderDecode

/-!
Put each occupied level into one base-b digit.
The low-order part of a sum fits below the scale for
the original energy labels whenever there are fewer
than b inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteLadder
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


def scale (d b K : ℕ) := K * b^d
def label (b K : ℕ) (i : Fin d) := b^i.val + i.val * scale d b K

theorem histogram (x : I → Z) (v : Z → ℕ) :
    ∑ k, v (x k) = ∑ i, PhaseDrift.counts x i * v i := by
  rw [← sum_fiberwise univ x]
  apply sum_congr rfl
  intro i _
  rw [show (∑ k with x k = i, v (x k)) =
    ∑ _k with x _k = i, v i from sum_congr rfl (fun k h => by rw [(mem_filter.mp h).2])]
  simp [PhaseDrift.counts]

omit [Fintype Z] in
theorem bounded (x : I → Z) (i : Z) : PhaseDrift.counts x i ≤ Fintype.card I :=
  (card_filter_le _ _).trans_eq card_univ

theorem digits (x : I → Fin d) (b : ℕ) :
    ∑ k, b^(x k).val = code b (PhaseDrift.counts x) :=
  histogram x (fun i => b^i.val)

theorem fits (x : I → Fin d) (p : 0 < d) (u : Fintype.card I < b)
    (v : 0 < K) : code b (PhaseDrift.counts x) < scale d b K := by
  have a : 0 < b := by omega
  calc
    _ = ∑ k, b^(x k).val := (digits x b).symm
    _ ≤ ∑ _k : I, b^(d-1) := sum_le_sum fun k _ =>
      Nat.pow_le_pow_right a (show (x k).val ≤ d-1 by omega)
    _ = Fintype.card I * b^(d-1) := by simp
    _ < b * b^(d-1) := Nat.mul_lt_mul_of_pos_right u (by positivity)
    _ = b^d := by rw [← pow_succ',Nat.sub_add_cancel p]
    _ ≤ scale d b K := Nat.le_mul_of_pos_left _ v

theorem extract (x : I → Fin d) (p : 0 < d) (u : Fintype.card I < b) (v : 0 < K) :
    (∑ k, label b K (x k)) % scale d b K = code b (PhaseDrift.counts x) := by
  simp only [label,sum_add_distrib,← sum_mul,digits]
  exact units (fits x p u v)

theorem occupation (x y : I → Fin d) (p : 0 < d) (u : Fintype.card I < b)
    (v : 0 < K) (e : ∑ k, label b K (x k) = ∑ k, label b K (y k)) :
    PhaseDrift.counts x = PhaseDrift.counts y := by
  have g (x : I → Fin d) (i : Fin d) : PhaseDrift.counts x i < b :=
    lt_of_le_of_lt (bounded x i) u
  apply inject (by omega : 0 < b) (g x) (g y)
  rw [← extract x p u v,← extract y p u v,e]

end ClockNetwork.FiniteLadder
