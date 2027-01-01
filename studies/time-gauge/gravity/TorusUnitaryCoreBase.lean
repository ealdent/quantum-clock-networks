import TorusUnitarySource

/-! # Short-time comparison of arbitrary approximations to a particle-banded generator. -/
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

/-- A sequence of bounded operators specifying a possibly unbounded
generator on a dense union. Only growth by two levels and a linear norm
bound are needed for uniqueness of the limit. -/
structure Scale (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a : ℝ) where
  cap : ℕ → E → Prop
  dense : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ n y, cap n y ∧ ‖x-y‖ < ε
  G : ℕ → ℝ → E →L[ℂ] E
  rise : ∀ n t x, cap n x → cap (n+2) (G n t x)
  C : ℝ
  pos : 0 < C
  growth : ∀ n t, |t| ≤ a → ∀ x, cap n x → ‖G n t x‖ ≤ C*((n:ℝ)+1)*‖x‖

/-- Uniform graph agreement on each level with no bound on the complement. -/
def Agrees (D : Scale E a) (A : ι → Path E) (κ : ι → ℝ) (l : Filter ι) : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ r, |r| ≤ a → ∀ x, D.cap n x →
    ‖(A i).generator (κ i) r x - D.G n r x‖ ≤ ε * ‖x‖

theorem back_error (A B : Path E) (κ θ s t : ℝ) (x y : E) (ε : ℝ)
    (hA : ‖A.generator κ s x - y‖ ≤ ε) (hB : ‖B.generator θ s x - y‖ ≤ ε) :
    ‖-back A κ s t x - -back B θ s t x‖ ≤
      ‖A.U κ s t y - B.U θ s t y‖ + 2*ε := by
  rw [←neg_sub',norm_neg]
  unfold back
  have h := norm_sub_le_norm_sub_add_norm_sub (A.U κ s t (A.generator κ s x))
    (A.U κ s t y) (B.U θ s t (B.generator θ s x))
  have h' := norm_sub_le_norm_sub_add_norm_sub (A.U κ s t y)
    (B.U θ s t y) (B.U θ s t (B.generator θ s x))
  rw [← map_sub,A.U_norm] at h
  rw [← map_sub,B.U_norm,norm_sub_rev y] at h'
  linarith only [h,h',hA,hB]
#print axioms back_error

end Core

end ADM.Quantum.TorusUnitary
