import Formal.ClockLampReturnHorizon
import Formal.ClockLampReturnProtocol

/-!
The calibrated dark input closes a strict triangle.
Consequently the three multipliers are distinct, even
though the last is shared by three energy bands.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

theorem unit_pair {x : ℂ} (q : Complex.normSq x = 1) : x * conj x = 1 := by
  rw [Complex.mul_conj,q,Complex.ofReal_one]

theorem length_one {x : ℂ} (q : Complex.normSq x = 1) : ‖x‖ = 1 := by
  rw [Complex.normSq_eq_norm_sq] at q
  nlinarith [norm_nonneg x]

theorem unequal {x y z : ℝ} {l : ℂ} (j : Complex.normSq l = 1)
    (r : 0 ≤ x) (s : 0 ≤ y) (p : 0 ≤ z) (q : z < x+y)
    (k : (x:ℂ)+y+l*z = 0) : False := by
  have b : l*z = -((x:ℂ)+y) := by linear_combination k
  have v := congrArg norm b
  rw [norm_neg,norm_mul,length_one j,← Complex.ofReal_add,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg p,abs_of_nonneg (add_nonneg r s),
    one_mul] at v
  exact q.ne v

theorem distinct (o : Setting α β) : α ≠ 1 ∧ β ≠ 1 ∧ α ≠ β := by
  obtain ⟨p,q,r,s,v,w⟩ := LampLimit.short
  have u : x₀+y₀+z₀ = 1 := by unfold z₀;ring
  have k := cancel o
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · rw [e] at k
    exact unequal o.second p.le v.le r.le (by linarith) (by linear_combination k)
  · rw [e] at k
    exact unequal o.first r.le v.le p.le (by linarith) (by linear_combination k)
  rw [← e] at k
  have g : Complex.normSq (conj α) = 1 := by rw [Complex.normSq_conj,o.first]
  apply unequal g p.le r.le v.le (by linarith)
  have b := unit_pair o.first
  linear_combination conj α * k - ((x₀:ℂ)+y₀)*b

end ClockNetwork.LampDirection
