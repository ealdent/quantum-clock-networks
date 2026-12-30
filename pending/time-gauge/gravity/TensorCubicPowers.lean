import TensorCubicDetune

/-! # Uniform estimate on the switched cubic polynomial -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

def mix (s t c : ℝ) (f : ℝ → ℂ) (X Y Z : ℝ) :=
  Fourier s t c f X 0 + X * Fourier s t c f X 1 +
    Y * Fourier s t c f X 2 + Z * Fourier s t c f X 3

theorem Bump.powers (h : Bump s t f) (hc : c ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S X B Y Z : ℝ, 0 ≤ S → 0 ≤ B → S ≤ X+2*B →
    |X| ≤ S → |Y| ≤ S^2 → |Z| ≤ S^3 →
    ‖mix s t c f X Y Z‖ * S^m ≤ C * (2+4*B)^(m+3) := by
  obtain ⟨a,ha,h0⟩ := h.term hc m 0 (by norm_num)
  obtain ⟨b,hb,h1⟩ := h.term hc m 1 (by norm_num)
  obtain ⟨d,hd,h2⟩ := h.term hc m 2 (by norm_num)
  obtain ⟨e,he,h3⟩ := h.term hc m 3 (by norm_num)
  refine ⟨a+b+d+e,by positivity,fun S X B Y Z hs hB hX hx hy hz => ?_⟩
  have v := h0 S X B 1 hs hB hX (by simp)
  rw [Complex.ofReal_one,one_mul] at v
  have hsum := add_le_add (add_le_add (add_le_add v
    (h1 S X B X hs hB hX (by simpa using hx))) (h2 S X B Y hs hB hX hy)) (h3 S X B Z hs hB hX hz)
  simp only [← add_mul] at hsum
  apply le_trans _ hsum
  unfold mix
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs _)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

theorem pairs_bound (T : Triple) : |T.pairs| ≤ T.sum^2 := by
  have := T.hx
  have := T.hy
  have := T.hz
  unfold Triple.pairs Triple.sum
  rw [abs_of_pos (by positivity)]
  nlinarith [mul_pos T.hx T.hy,mul_pos T.hy T.hz,mul_pos T.hz T.hx]

theorem prod_bound (T : Triple) : |T.prod| ≤ T.sum^3 := by
  rw [abs_of_pos T.prod_pos,pow_succ,sq]
  have := T.hx
  have := T.hy
  have := T.hz
  unfold Triple.prod Triple.sum
  gcongr <;> linarith

theorem Bump.contribution_bound (h : Bump s t f) (hc : c ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, ‖contribution s t c f T‖ * T.sum^m ≤ C := by
  obtain ⟨C,hC,b⟩ := h.powers hc m
  refine ⟨C*(2+4*0)^(m+3),by positivity,fun T => ?_⟩
  exact b _ _ _ _ _ T.positive.le le_rfl (by simp) (abs_of_pos T.positive).le
    (pairs_bound T) (prod_bound T)

#print axioms Bump.powers
#print axioms Bump.contribution_bound

end Window

end ADM.Quantum.HJ.TensorCubic
