import Formal.ClockDateRiskFlat

/-!
The spectral upper estimate holds even past loss of linear independence. For η at least one the denominator becomes one and the resulting global estimate is the standard total overlap bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateRisk
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader
variable {f g : ℝ → ℝ} {x y η : ℝ} {R K : Mat Z}

theorem scalar (v : 0 ≤ x) : 2*(x - Real.sqrt x) ≤ x*x-x := by
  let t := Real.sqrt x
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have g := mul_nonneg (mul_nonneg ht (sq_nonneg (t-1))) (show 0 ≤ t+2 by linarith)
  have b : x*x-x-2*(x-t) = t*(t-1)^2*(t+2) := by
    calc
      _ = (t^2)*(t^2)-t^2-2*(t^2-t) := by rw [show t^2=x from Real.sq_sqrt v]
      _ = _ := by ring
  exact sub_nonneg.mp (g.trans_eq b.symm)

theorem large (a : A.PosSemidef) : 2*deficit A ≤ loss A := by
  have h := a.isHermitian
  have t : A.trace.re = ∑ i, h.eigenvalues i := by
    simpa only [cfc_id ℝ _ h.isSelfAdjoint,id_eq] using sum_trace h id
  have e : (A*A).trace.re = ∑ i, h.eigenvalues i * h.eigenvalues i := by
    have v := sum_trace h (fun x => id x * id x)
    rw [← mul h,cfc_id ℝ _ h.isSelfAdjoint] at v
    exact v
  rw [deficit,loss,t,e,sum_trace h,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun i _ => scalar (a.eigenvalues_nonneg i)

theorem finite (h : Family P) (p : 0 ≤ η) (e : loss (base P) ≤ η^2) (o : I) :
    denom (-η) * risk P (pretty P o) ≤ loss (base P) := by
  rcases lt_or_ge η 1 with b|b
  · rw [denom,← sub_eq_add_neg]
    exact achievable h p b e o
  rw [denom,Real.sqrt_eq_zero_of_nonpos (by linarith),add_zero,one_pow,one_mul]
  exact (total h o).trans (large (sum_pos h))

theorem achieve (p : 0 < c) (q : ∀ i, State (U i)) (v : ∀ i, Flat c (U i))
    (g : 0 ≤ η) (e : c^2 * TickLimit.cross U ≤ η^2) (o : I) :
    let M := reader c U o
    Reservoir.POVM M ∧
    (∀ H, (∀ i, Commute H (U i)) → ∀ i, Commute H (mat (M i))) ∧
    denom (-η) * DateReader.errors M U ≤ value c U := by
  have h := family p.le q v
  refine ⟨povm h o,fun _ t i => conserves h (fun j => ?_) o i,?_⟩
  · exact (t j).smul_right _
  have t := finite h g ((loss_eq p.le q v).trans_le e) o
  rw [risk_eq c q,loss_eq p.le q v] at t
  apply le_of_mul_le_mul_left _ p
  unfold value reader
  linarith only [t]

end ClockNetwork.DateRisk
