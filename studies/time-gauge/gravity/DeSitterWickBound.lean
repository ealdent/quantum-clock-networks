import DeSitterWickRapid

/-! # A weighted absolute majorant for an interaction column -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


def growth (n : ℕ) := n + 8 + 2 + 3

theorem estimate {E E' K A C P : ℝ} {n : ℕ}
    (hE : 0 ≤ E) (hE' : 0 ≤ E') (hK : 0 < K) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hp : P ≤ (1+E)^3) (he : 1 + E' ≤ 2*(1+E)*K)
    (h : A * K^(n+8) ≤ C * (2 + 4*(3*E))^(growth n)) :
    A * P * (1+E')^n ≤ C * 12^(growth n) * 2^n * (1+E)^(growth n + 3 + n) * (1/K^8) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < K^8)]
  calc
    _ ≤ A * (1+E)^3 * (2*(1+E)*K)^n * K^8 := by gcongr
    _ = A * K^(n+8) * (1+E)^3 * (2*(1+E))^n := by
      rw [pow_add,mul_pow (2*(1+E))]
      ring
    _ ≤ C * (2 + 4*(3*E))^(growth n) * (1+E)^3 * (2*(1+E))^n := by gcongr
    _ ≤ C * (12*(1+E))^(growth n) * (1+E)^3 * (2*(1+E))^n := by gcongr; linarith
    _ = _ := by rw [mul_pow,mul_pow,pow_add,pow_add]; ring

def tailWeight (e : Catalog) (l : Channel e) := 1 / Burst.sumK l.1.val ^ 8

theorem tailWeight_nonneg (e : Catalog) (l : Channel e) : 0 ≤ tailWeight e l := by
  unfold tailWeight
  positivity

theorem tailWeight_sum (e : Catalog) : Summable (tailWeight e) := by
  have h := (Burst.eighth_sum e).mul_of_nonneg
    (hasSum_fintype (fun _ : Signs × Bool => (1:ℝ))).summable
    (by intro g; dsimp; positivity) (by intro j; dsimp; exact zero_le_one)
  simpa only [mul_one] using h

theorem majorant {e : Catalog} {B : Coeffs e} (h : Rapid e B) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Balanced e) (l : Channel e),
      ‖ampEntry e B w l‖ * weight e (dest e w l) n ≤
      C * weight e w (growth n + 3 + n) * tailWeight e l := by
  obtain ⟨C,hC,hb⟩ := h (n+8)
  refine ⟨C * 12^(growth n) * 2^n,by positivity,fun w l => ?_⟩
  rw [ampEntry_eq]
  by_cases hl : ladder e l.1.val l.2.2 l.2.1 w.val = 0
  · rw [hl,mul_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (weight_nonneg _ _ _)) (tailWeight_nonneg _ _)
  have hE := energy_nonneg e w.val
  exact estimate hE (energy_nonneg _ _) (Burst.sumK_pos _) (norm_nonneg _) hC
    (ladder_le _ _ _ _ _) (dest_energy e w l)
    (hb l.1 l.2.1 (3 * energy e w.val) (by positivity) (loss_bound _ _ _ _ _ hl))

#print axioms estimate
#print axioms tailWeight_sum
#print axioms majorant
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
