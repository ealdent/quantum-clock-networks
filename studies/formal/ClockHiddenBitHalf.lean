import Formal.ClockHiddenBitReader

/-!
The independent sharp-reference experiment has minimax absolute error
exactly one half. This statement quantifies over all inputs to the
binary test, even when the reference and the apparatus can be large.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {F K : Operator X} {e t : ℝ}

open Storage Challenge Witness

def fair (X : Type) := Monitor.paint (fun _ : X => (1/2:ℝ))

omit [Fintype X] in
theorem fair_commutes (H : Operator X) : Commute H (fair X) := by
  have g (u : X → ℂ) : fair X u = (↑(1/2:ℝ):ℂ) • u := rfl
  apply LinearMap.ext
  intro u
  rw [Module.End.mul_apply,Module.End.mul_apply,g,g,map_smul]

theorem fair_reads (H : Operator X) (b : Effect P) (r : Reference Y)
    {ε : ℝ} (h : 1/2 ≤ ε) : reads H P r ε := by
  refine ⟨fair _,Monitor.paint_effect _ (fun _ => by norm_num),fair_commutes _,fun u => ?_⟩
  rw [fair,Monitor.paint_mean,← mul_sum,← weight,mass_product,r.normalized,mul_one]
  obtain a := mul_le_mul_of_nonneg_right h (weight_nn u)
  exact abs_le.mpr ⟨by linarith only [b.upper u,a],by linarith only [b.lower u,a]⟩

theorem Twins.exact_half (W : Twins F K P e) (s : SymmetricOp F) (k : SymmetricOp K)
    (b : Effect P) {c : ℝ} (a : c ≠ 0) (r : Reference Y) (z : r.variance = 0) (ε : ℝ) :
    reads (F+(c:ℂ) • K) P r ε ↔ 1/2 ≤ ε := by
  refine ⟨?_,fair_reads _ b r⟩
  rintro ⟨T,m,q,j⟩
  let D : Reader (F+(c:ℂ) • K) Y := ⟨r,T,m,q⟩
  exact W.barrier (f:=D.yes) ((W.full c a).sharp D (Stationary.combined s k c) z)
    (j W.u) (j W.v)

end ClockNetwork.HiddenBit
