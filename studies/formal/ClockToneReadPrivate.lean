import Formal.ClockToneReadPartners

/-!
On either whole four-dimensional half, every local
operator has exactly its normalized trace as expectation.
This holds for all phases, origins and frequency ratios.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}
variable {w : Index → ℝ}
open Witness Selection Monitor

theorem diagonal (v : Site → ℂ) (w : Joint → ℂ) :
    dot (encode v) w = ∑ i, conj (v i) * w (i,i) := by
  simp [dot,Fintype.sum_prod_type,entry]

theorem row (v : Site → ℂ) (i : Site) :
    (fun j => encode v (i,j)) = v i • Meter.ket i := by
  funext j
  by_cases h : i=j <;> simp [entry,Meter.ket,h]

theorem column (v : Site → ℂ) (i : Site) :
    (fun j => encode v (j,i)) = v i • Meter.ket i := by
  funext j
  by_cases h : i=j
  · simp [entry,Meter.ket,h]
  simp [entry,Meter.ket,h,Ne.symm h]

def mixed (M : Operator Site) := (∑ i, (M (Meter.ket i) i).re)/4

theorem marginal (r β t : ℝ) (M : Operator Site) :
    mean (joined M 0) (state r β t) = mixed M ∧
    mean (joined 0 M) (state r β t) = mixed M := by
  have e : ∀ i, conj (source r β t i) * (source r β t i * M (Meter.ket i) i) =
      (1/4:ℂ) * M (Meter.ket i) i := by
    intro i
    rw [← mul_assoc,← Complex.normSq_eq_conj_mul_self,flat,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
  have y : (∑ i, (1/4:ℂ) * M (Meter.ket i) i).re = mixed M := by
    rw [mixed,Complex.re_sum,sum_div]
    exact sum_congr rfl fun i _ => by simp [Complex.mul_re]; ring
  constructor
  · rw [mean,state,diagonal,← y]
    simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,column,map_smul,Pi.smul_apply,
      smul_eq_mul,LinearMap.zero_apply,Pi.zero_apply,add_zero,e]
  rw [mean,state,diagonal,← y]
  simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,row,map_smul,Pi.smul_apply,
    smul_eq_mul,LinearMap.zero_apply,Pi.zero_apply,zero_add,e]

end ClockNetwork.ToneRead
