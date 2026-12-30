import TorusReadProtocol
import TorusReadShots

/-! # Reading a finite-cutoff experiment with a fixed limiting calibration -/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

omit [CompleteSpace E] in
theorem probability_stable {p x y : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |probability p x - probability p y| ≤ 2 * ‖x-y‖ := by
  have ha : ‖⟪p,x⟫_ℂ‖ ≤ 1 := by simpa [hp,hx] using norm_inner_le_norm (𝕜:=ℂ) p x
  have hb : ‖⟪p,y⟫_ℂ‖ ≤ 1 := by simpa [hp,hy] using norm_inner_le_norm (𝕜:=ℂ) p y
  have hc : |‖⟪p,x⟫_ℂ‖ - ‖⟪p,y⟫_ℂ‖| ≤ ‖x-y‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← inner_sub_right]
    simpa [hp] using norm_inner_le_norm (𝕜:=ℂ) p (x-y)
  rw [probability,probability,sq_sub_sq,abs_mul,abs_of_nonneg
    (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) hc (abs_nonneg _) (by norm_num)

variable (A B : Path E) (κ s t : ℝ)

theorem bias {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    {δ : ℝ} (h : ∀ r ∈ uIcc s t, ‖A.H r - B.H r‖ ≤ δ) :
    |read A κ s p x t - read B κ s p x t| ≤ 2 * (|κ| * δ * |t-s|) := by
  have hA := (A.U_norm κ s t x).trans hx
  have hB := (B.U_norm κ s t x).trans hx
  apply (probability_stable hp hA hB).trans
  have e := A.evolve_comparison B κ s t h x
  rw [hx,mul_one] at e
  exact mul_le_mul_of_nonneg_left e zero_le_two

namespace Protocol
variable {A κ s} {p q : E} {z : ℂ} (P : Protocol A κ s p q z)
variable {r : ℝ} (h : Ramp (read A κ s p (balanced p q z)) s r (κ * (z * ⟪p,A.H s q⟫_ℂ).im))

/-- The observation error is a measurable event on a concrete finite set of bit strings. -/
theorem measurable_error (N : ℕ) (δ : ℝ) :
    MeasurableSet {ω : Data N | δ < |t - h.decode (frequency ω)|} :=
  measurableSet_lt measurable_const
    (measurable_const.sub (h.decode_continuous.measurable.comp frequency_measurable)).abs

include P

/-- Ideal repetitions with re-preparation at time s. -/
theorem ideal {N : ℕ} {ε : ℝ} (ht : t ∈ window s r) (he : 0 < ε) (hN : 0 < N) :
    (sample (read A κ s p (balanced p q z) t) N).real
      {ω | ε / (|κ * (z * ⟪p,A.H s q⟫_ℂ).im|/2) < |t - h.decode (frequency ω)|} ≤
        1 / (4 * (N:ℝ) * ε^2) := by
  have hp := read_mem A κ s t p _ P.target P.unit
  simpa only [zero_add] using h.shots (b:=0) ht hp (by simp) he hN

/-- A reference curve and its decoder apply even when the actual evolution
uses a different Hamiltonian with a controlled error on the same window. -/
theorem cutoff {N : ℕ} {δ ε : ℝ} (ht : t ∈ window s r)
    (hδ : ∀ u ∈ window s r, ‖A.H u - B.H u‖ ≤ δ) (he : 0 < ε) (hN : 0 < N) :
    (sample (read B κ s p (balanced p q z) t) N).real
      {ω | (2 * (|κ| * δ * r) + ε) / (|κ * (z * ⟪p,A.H s q⟫_ℂ).im|/2) <
        |t - h.decode (frequency ω)|} ≤ 1 / (4 * (N:ℝ) * ε^2) := by
  have hd : 0 ≤ δ := (norm_nonneg (A.H s - B.H s)).trans (hδ s h.center)
  have hb := bias A B κ s t P.target P.unit (δ:=δ)
    (fun u hu => hδ u (uIcc_subset_Icc h.center ht hu))
  have hl : |t-s| ≤ r := abs_le.mpr
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact h.shots ht (read_mem B κ s t p _ P.target P.unit)
    (hb.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl (mul_nonneg (abs_nonneg _) hd)) zero_le_two)) he hN

end Protocol

#print axioms bias
#print axioms Protocol.ideal
#print axioms Protocol.cutoff

end ADM.Quantum.TorusRead
