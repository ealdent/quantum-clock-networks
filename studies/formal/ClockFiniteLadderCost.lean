import Formal.ClockFiniteLadderFinite

/-!
For the Fourier source, resolving occupation counts
through length r forces the exact r + 1 threshold under
uncertainty in time alone. Only this finite condition is
needed. It is preserved by normalization of endpoints.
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


theorem cost (p : 0 < r) (q : r < d) (a : Ladder A B δ)
    (h : Distinguishes A r) :
    ExactCost (ExchangeRead.localFreq A) (band d r) (r+1) := by
  let F := ExchangeRead.localFreq (Y:=Fin d) A
  have k := source p q.le
  have v (n : ℕ) : Enough F (band d r) n ↔ r+1 ≤ n := threshold a.first.injective p q n
  have t (n : ℕ) : PhaseDrift.Possible (Unknown F) F (band d r) n ↔ r+1 ≤ n := by
    refine ⟨fun e => ?_,fun e => enough k (BandDetune.stationary a r) F ((v n).mpr e)⟩
    by_contra! b
    have u : n ≤ r := by omega
    have w := FiniteLadder.necessary k e (fun I _ y => short h (y.trans u) r)
    exact b.not_ge ((v n).mp w)
  exact ⟨t,fun _ _ e n => (any_interval k e).trans (t n)⟩

theorem affine (a : Distinguishes A m) {o l : Fin d} (h : A o < A l) (b : 0 < l.val) :
    Distinguishes (BandDetune.normalized A o l) m := by
  intro I _ u x y e
  have g : 0 < (l.val:ℝ) / (A l - A o) := div_pos (by exact_mod_cast b) (sub_pos.mpr h)
  simp only [PhaseDrift.frequency,BandDetune.normalized,← sum_mul,mul_left_inj' g.ne',
    sum_sub_distrib,sub_left_inj] at e
  exact a u x y e

theorem restored_counts (p : 0 < K) (g : 1 < b) {o l : Fin d}
    (h : o < l) {m : ℕ} (u : m < b) : Distinguishes (leftLevel b K o l) m := by
  intro I _ a x y
  refine affine (m:=m) ?_ (strict d p g h) (by omega) a x y
  intro J _ c z w
  exact decode (by omega) p g (c.trans_lt u)

end ClockNetwork.FiniteLadder
