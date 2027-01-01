import SliceTileCost

/-! # Temporal and spatial data used for the lift -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open scoped InnerProduct Real
open Pair LocalAction.Torus
variable {E H K : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {G : ℝ → Op E} {δ r t a R : ℝ} {n : ℕ} {p : ℤ × ℤ} {x y : X}

/-- Local factorization of the operator commutator on a time window. The
two maps will act on opposite ends of each contributing pair of cells. -/
structure Factors (G : ℝ → Op E) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  left : ℝ → ℝ → ℝ → (E →L[ℂ] H)
  right : ℝ → ℝ → ℝ → (E →L[ℂ] H)
  D : ℝ
  price : 0 < D
  bound : ∀ a R t, |a| ≤ 5 → 0 < R → R ≤ 1 → t ∈ Icc a (a+4*R) →
    ‖left a R t‖^2 ≤ D*R ∧ ‖right a R t‖^2 ≤ D*R
  first : ∀ a R, 0 < R → ContinuousOn (left a R) (Icc a (a+4*R))
  second : ∀ a R, 0 < R → ContinuousOn (right a R) (Icc a (a+4*R))
  sameL : ∀ a R r t, 0 < R → r ∈ Icc a (a+4*R) → t ∈ Icc a (a+4*R) → ∀ v w,
    ⟪left a R r v,left a R t w⟫_ℂ - ⟪left a R t v,left a R r w⟫_ℂ = 0
  sameR : ∀ a R r t, 0 < R → r ∈ Icc a (a+4*R) → t ∈ Icc a (a+4*R) → ∀ v w,
    ⟪right a R r v,right a R t w⟫_ℂ - ⟪right a R t v,right a R r w⟫_ℂ = 0
  both : ∀ a R r t, 0 < R → r ∈ Icc a (a+4*R) → t ∈ Icc a (a+4*R) → ∀ v w,
    ⟪left a R r v,right a R t w⟫_ℂ - ⟪right a R t v,left a R r w⟫_ℂ =
      ⟪v,(G r*G t-G t*G r) w⟫_ℂ

/-- Translations on auxiliary degrees of freedom, with the constant spatial
mode removed. Only the real overlap and its outside value enter the test. -/
structure Packets (H K : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  U : X → K →ₗᵢ[ℂ] K
  Z : ℝ → X → (H →L[ℂ] K)
  κ : ℝ → X → X → ℝ
  noFixed : ∀ v : K, (∀ d, U d v = v) → v = 0
  zero : ∀ v, U 0 v = v
  add : ∀ d e v, U (d+e) v = U d (U e v)
  continuous : ∀ v, Continuous (fun d => U d v)
  move : ∀ R d x v, U d (Z R x v) = Z R (d+x) v
  overlap : ∀ R x y v w, ⟪Z R x v,Z R y w⟫_ℂ = (κ R x y:ℂ)*⟪v,w⟫_ℂ
  outside : ∀ {R x y}, 0 < R → R ≤ 1 → R < chord x y → κ R x y = -1
  norm_sq : ∀ {R}, 0 < R → R ≤ 1 → ∀ x v,
    ‖Z R x v‖^2 = ((π/R)^3-1)*‖v‖^2

variable (P : Packets H K)

theorem Packets.reverse (R : ℝ) (x y : X) (v w : H) :
    ⟪P.Z R y v,P.Z R x w⟫_ℂ = (P.κ R x y:ℂ)*⟪v,w⟫_ℂ := by
  rw [← inner_conj_symm,P.overlap,map_mul,Complex.conj_ofReal,inner_conj_symm]
#print axioms Packets.reverse

end Mesh

end ADM.Slice
