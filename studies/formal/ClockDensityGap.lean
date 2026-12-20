import Formal.ClockDensityPair

/-!
Measure approximation of a ray by the squared Hilbert norm.
Orthogonal band resolution turns a componentwise phase estimate
into a bound on the whole state, independent of ambient dimension.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage Spectrum HiddenBit Stationary Selection
variable {X : Type} [Fintype X]
variable {F K P : Operator X} {e a b t : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)

variable {u v : X → ℂ} {c : ℂ} {d : Fin 28 → ℂ}
include s
theorem ray (w : weight u = 1) (r : ∀ i, B.part i v = d i • B.part i u)
    {ε : ℝ} (p : ∀ i, B.part i u ≠ 0 →
      ‖rotation (-(b+a*levels i)) t-c*d i‖ ≤ ε) :
    weight (flow B a b t u-c • v) ≤ ε^2 := by
  rw [← Grouped.mass B]
  calc
    _ ≤ ∑ i, ε^2 * weight (B.part i u) := by
      apply sum_le_sum
      intro i _
      rw [map_sub,on_band B a b s,map_smul,r i,smul_smul,← sub_smul,smul_mass]
      by_cases j : B.part i u = 0
      · simp [j,weight]
      rw [← Complex.sq_norm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (p i j) 2)
        (weight_nn _)
    _ = ε^2 := by rw [← mul_sum,Grouped.mass,w,mul_one]

def base (a b t : ℝ) := rotation (-(b+a*levels 24)) t

omit s in
theorem relative (a b t : ℝ) (i : Fin 4) (z : ℂ) :
    ‖rotation (-(b+a*levels (index i))) t-base a b t*z‖ =
      ‖rotation (four a i) t-z‖ := by
  have e : rotation (-(b+a*levels (index i))) t =
      base a b t * rotation (four a i) t := by
    rw [base,← add,four]
    congr 1
    ring
  rw [e,← mul_sub,norm_mul,base,mod_one,one_mul]

end ClockNetwork.Density
