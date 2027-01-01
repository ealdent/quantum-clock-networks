import TorusUnitaryCoreStep

/-! # Factorial control at a fixed iteration depth. -/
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

variable {D : Scale E a} {A : ι → Path E} {κ : ι → ℝ}

theorem iterate (ha : Agrees D A κ l) (k n : ℕ) (hM : D.C*((n:ℝ)+2*k+1) ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in l ×ˢ l, ∀ x, D.cap n x → ∀ s t, |s| ≤ a → |t| ≤ a → |t-s| ≤ 1 →
      ‖(A p.1).U (κ p.1) s t x - (A p.2).U (κ p.2) s t x‖ ≤
        (term M k |t-s| + ε) * ‖x‖ := by
  induction k generalizing n ε with
  | zero =>
    refine Eventually.of_forall fun p x _ s t _ _ _ => (norm_sub_le _ _).trans ?_
    rw [Path.U_norm,Path.U_norm]
    simp only [term,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
    linarith only [mul_nonneg he.le (norm_nonneg x)]
  | succ k ih =>
    have hm : D.C*((n:ℝ)+1) ≤ M := le_trans (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]) D.pos.le) hM
    have hp : 0 < M := lt_of_lt_of_le (mul_pos D.pos (by positivity)) hm
    let η := ε / (M+2)
    have hη : 0 < η := by unfold η; positivity
    have hc : (M+2)*η ≤ ε := (mul_div_cancel₀ ε (by positivity : M+2 ≠ 0)).le
    have hm' : D.C*((↑(n+2:ℕ):ℝ)+2*k+1) ≤ M := by
      push_cast at hM ⊢
      convert hM using 1
      ring
    have hc' := ha n η hη
    filter_upwards [ih (n+2) hm' hη,hc'.prod_mk hc'] with p h1 h2
    exact advance hm hη.le he.le hc h2.1 h2.2 h1
#print axioms iterate

end Core

end ADM.Quantum.TorusUnitary
