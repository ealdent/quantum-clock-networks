import GraphKinematicsTrace

/-! # The mixed first row after antisymmetrization -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : Positions D E} {H G : s.Operator} {x y : E} {d : D → E} {L : D → ℂ}

/-- The unit vector is not required to be in either extension's product domain. -/
def channel (s : Positions D E) (H G : s.Operator) (x y : E) (p : D) : ℂ :=
  ⟪x,H (s.insertion p)⟫_ℂ - ⟪y,G (s.insertion p)⟫_ℂ

def Rule (s : Positions D E) (d : D → E) (L : D → ℂ) : Prop :=
  ∀ p t, L (p*t) = ⟪s.J (star p),d t⟫_ℂ + ⟪s.J (star t),d p⟫_ℂ

def Unbounded (s : Positions D E) (L : D → ℂ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ p, C * ‖s.J p‖ < ‖L p‖

theorem Rule.zero (h : Rule s d L) (hd : ∀ p, d p = 0) : ∀ p, L p = 0 := by
  intro p
  simpa [hd] using h 1 p

theorem Unbounded.no_vector (h : Unbounded s L) : ¬∃ u, ∀ p, L p = ⟪u,s.J p⟫_ℂ := by
  rintro ⟨u,hu⟩
  obtain ⟨p,hp⟩ := h _ (norm_nonneg u)
  rw [hu] at hp
  exact hp.not_ge (norm_inner_le_norm _ _)

theorem variation_rule {q r : Tensor D} {A B : s.Potential} {d₁ d₂ : D → E}
    (v : s.Variation q A x d₁) (w : s.Variation r B y d₂)
    (h : s.Develops q A H) (g : s.Develops r B G) (he : v.y = w.y) :
    Rule s (d₁ - d₂) (channel s H G x y) := by
  intro p t
  rw [channel,v.dual h,w.dual g,v.derivation,w.derivation,he]
  simp only [Pi.sub_apply,inner_sub_right]
  abel

#print axioms Rule.zero
#print axioms Unbounded.no_vector
#print axioms variation_rule

end ADM.GraphKinematics.Skew
