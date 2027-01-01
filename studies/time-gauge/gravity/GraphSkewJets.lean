import GraphSkew

/-! # The value and transverse derivative are the two obstructions -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {P : Mode.Sector s d} {z a b c e : Ω → ℕ → ℂ}

variable {X C : Type} [TopologicalSpace X] [Fintype C] {W : X → Vec ℂ} {K : ℂ}

/-- A general two-point smearing of the vacuum row. A is its value on the
diagonal and B its derivative in the second variable there. Subtract the
ordinary potential product and the smooth metric translation score first. -/
structure Jets (s : Positions D (Lp ℂ 2 μ)) (L : D → ℂ) (C : Type) [Fintype C]
    (K J : ℂ) (A : X → ℂ) (B : X → Vec ℂ) where
  regular : Lp ℂ 2 μ
  der : D → Lp ℂ 2 μ
  rule : Rule s der (fun p => L p - ⟪regular,s.J p⟫_ℂ)
  second : Curvature.Survey s der C K A (fun _ => 1)
  first : (∀ x, A x = 0) → Survey s der C J B
  zero : (∀ x, A x = 0) → (∀ x, B x = 0) → ∀ p, der p = 0

namespace Jets
variable [IsProbabilityMeasure μ] {L : D → ℂ} {J : ℂ} {A : X → ℂ} {B : X → Vec ℂ}
    (v : Jets s L C K J A B)
include v
theorem trace (ho : ∃ x, A x ≠ 0) :
    Unbounded s (fun p => L p - ⟪v.regular,s.J p⟫_ℂ) := by
  obtain ⟨x,hx⟩ := ho
  obtain ⟨k,p,m,hs⟩ := v.second.signal ⟨x,by simpa using hx⟩
  let c := (v.second.rays k p).carrier m
  obtain ⟨y,hne,hy⟩ := Curvature.response_limit c hs
  exact v.rule.growth c.vanishes hne hy

theorem criterion :
    (∃ z, ∀ p, L p = ⟪z,s.J p⟫_ℂ) ↔ (∀ x, A x = 0) ∧ ∀ x, B x = 0 := by
  constructor
  · rintro ⟨z,hz⟩
    have hr : ∃ u, ∀ p, L p - ⟪v.regular,s.J p⟫_ℂ = ⟪u,s.J p⟫_ℂ :=
      ⟨z-v.regular,fun p => by rw [hz,inner_sub_left]⟩
    have ha (x) : A x = 0 := by
      by_contra he
      exact (v.trace ⟨x,he⟩).no_vector hr
    exact ⟨ha,((v.first ha).bounded_iff v.rule (v.zero ha)).mp hr⟩
  · rintro ⟨ha,hb⟩
    exact ⟨v.regular,fun p => sub_eq_zero.mp (v.rule.zero (v.zero ha hb) p)⟩
end Jets

#print axioms Jets.trace
#print axioms Jets.criterion

end ADM.GraphKinematics.Skew
