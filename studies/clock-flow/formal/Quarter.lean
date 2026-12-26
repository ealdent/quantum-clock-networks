import ClockFlow.GraphCore

/-! Transfer a factorization of bounded operators to the graph of
the self-adjoint quarter power. Keep the unbounded domains explicit. -/
noncomputable section
namespace ClockFlow.Ratio
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A B T R : E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
  {Γ : E → E → Prop} {x y h k z : E} {c : ℝ}

/-- Self-adjointness of a possibly unbounded operator as a relation. -/
def SelfDual (Γ : E → E → Prop) :=
  ∀ x y, Γ x y ↔ ∀ h k, Γ h k → inner ℂ y h = inner ℂ x k

def Herm (A : E →L[ℂ] E) :=
  ∀ u v, inner ℂ u (A v) = inner ℂ (A u) v

def compare (U V : E ≃ₗᵢ[ℂ] E) (x : E) := U.symm (V.symm (U (V x)))

theorem unitary (U : E ≃ₗᵢ[ℂ] E) (x k : E) : inner ℂ x (U.symm k) = inner ℂ (U x) k := by
  rw [← U.inner_map_map x,U.apply_symm_apply]

theorem cancel (a : Side Γ A U) (b : Side Γ B V) (p : Herm A)
    (t : ∀ h k, Γ h k → inner ℂ z (A (B h)) = inner ℂ x (U.symm (V.symm k))) :
    ∀ h k, Γ h k → inner ℂ z h = inner ℂ x k := by
  intro h k g
  apply a.core g
  intro v w q
  rw [p,unitary]
  apply b.core q
  intro i j m
  rw [← p,← unitary]
  exact t i j m

theorem transport (a : Side Γ A U) (b : Side Γ B V) (p : Herm A)
    (d : SelfDual Γ) (g : Γ x y)
    (w : ∀ m, inner ℂ z (A (B m))=inner ℂ y (B (A m))) :
    Γ (compare U V x) z := by
  apply (d _ _).mpr
  apply cancel a b p
  intro h k s
  rw [w, (d _ _).mp g _ _ (b.step (a.step s)),unitary,unitary,compare,
    U.symm.inner_map_map,V.symm.inner_map_map]

theorem equal (p : Herm A) (q : Herm B)
    (w : ∀ m, inner ℂ z (A (B m))=inner ℂ y (B (A m))) :
    B (A z) = A (B y) := by
  apply ext_inner_right ℂ
  intro v
  rw [← q,← p,w, q,p]

end ClockFlow.Ratio
