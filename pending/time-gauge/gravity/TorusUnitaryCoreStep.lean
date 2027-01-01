import TorusUnitaryCoreBase

/-! # Advance the comparison one particle band at a time. -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Core
attribute [local instance] Path.realE
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a M d : ℝ} {l : Filter ι}

variable {D : Scale E a} {k n : ℕ} {A B : Path E} {κ θ : ℝ}

theorem advance (hM : D.C*((n:ℝ)+1) ≤ M) {η ε : ℝ} (hη : 0 ≤ η) (he : 0 ≤ ε)
    (hc : (M+2)*η ≤ ε)
    (hA : ∀ r, |r| ≤ a → ∀ x, D.cap n x → ‖A.generator κ r x - D.G n r x‖ ≤ η * ‖x‖)
    (hB : ∀ r, |r| ≤ a → ∀ x, D.cap n x → ‖B.generator θ r x - D.G n r x‖ ≤ η * ‖x‖)
    (hi : ∀ y, D.cap (n+2) y → ∀ s t, |s| ≤ a → |t| ≤ a → |t-s| ≤ 1 →
      ‖A.U κ s t y - B.U θ s t y‖ ≤ (term M k |t-s| + η) * ‖y‖)
    (x : E) (hx : D.cap n x) (s t : ℝ) (hs : |s| ≤ a) (ht : |t| ≤ a) (hd : |t-s| ≤ 1) :
    ‖A.U κ s t x - B.U θ s t x‖ ≤ (term M (k+1) |t-s| + ε) * ‖x‖ := by
  obtain ⟨e,he',hs'⟩ := direction s t
  let f := fun r => A.U κ (t+r*e) t x - B.U θ (t+r*e) t x
  let g := fun r => e • (-back A κ (t+r*e) t x) - e • (-back B θ (t+r*e) t x)
  have hf (r : ℝ) : HasDerivAt f (g r) r := (source A κ t e x r).sub (source B θ t e x r)
  have h0 : f 0 = 0 := by simp [f]
  have hp : 0 ≤ M := (mul_nonneg D.pos.le (by positivity : (0:ℝ) ≤ n+1)).trans hM
  have hbound (r : ℝ) (hr : r ∈ Ico 0 |t-s|) :
      ‖g r‖ ≤ (M * term M k r + ε) * ‖x‖ := by
    obtain ⟨hw,hr'⟩ := stay hs ht he' hs' hr
    unfold g
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,he',one_mul]
    refine (back_error A B κ θ _ t x _ _ (hA _ hw x hx) (hB _ hw x hx)).trans ?_
    have hh := hi _ (D.rise n (t+r*e) x hx) _ _ hw ht (hr'.trans_le (hr.2.le.trans hd))
    rw [hr'] at hh
    have hgr := (D.growth n _ hw x hx).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg x))
    have hstep := hh.trans (mul_le_mul_of_nonneg_left hgr (add_nonneg (term_nn hp k hr.1) hη))
    exact (add_le_add hstep le_rfl).trans (by
      linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg x)])
  have hz := integrate_step k hf h0 (norm_nonneg x) he (abs_nonneg _) hd hbound
  unfold f at hz
  rwa [←hs'] at hz
#print axioms advance

end Core

end ADM.Quantum.TorusUnitary
