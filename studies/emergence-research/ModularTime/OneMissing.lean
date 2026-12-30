import ModularTime.AccessGram
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}

variable {A : Lab J H} {B : Lab J K} {e : J}
variable {w : H}

def Edge (A : Lab J H) (w : H) (i j : J) := ⟪A.row i j,w⟫_ℝ ≠ 0

/-- For complex projectors take w = i g. The span of g and P_j g
over the reals is allowed to miss this one direction. -/
structure Rich (A : Lab J H) (w : H) (e : J) : Prop where
  gap : ∀ x, (∀ i, ⟪A.v i,x⟫_ℝ = 0) → ∃ c : ℝ, x = c • w
  anti : ∀ i j, ⟪A.row i j,w⟫_ℝ + ⟪A.row j i,w⟫_ℝ = 0
  active : ∀ i, i ≠ e → ∃ j, Edge A w i j
  connected : ∃ r, r ≠ e ∧ ∀ i, i ≠ e → Relation.ReflTransGen (Edge A w) r i

variable [CompleteSpace H]

theorem Rich.perp (R : Rich A w e) {x : H} (z : ⟪x,w⟫_ℝ = 0) :
    x ∈ closure (span ℝ (range A.v) : Set H) := by
  change x ∈ (span ℝ (range A.v)).topologicalClosure
  rw [← orthogonal_orthogonal_eq_closure,mem_orthogonal']
  intro y hy
  obtain ⟨c,rfl⟩ := R.gap y (fun i => (mem_orthogonal _ y).mp hy _
    (subset_span (mem_range_self i)))
  rw [real_inner_smul_right,z,mul_zero]

theorem Rich.full (R : Rich A w e) (s : Set H) (v : range A.v ⊆ s)
    {x : H} (p : x ∈ s) (q : ⟪x,w⟫_ℝ ≠ 0) : Dense (span ℝ s : Set H) := by
  intro t
  change t ∈ (span ℝ s).topologicalClosure
  rw [← orthogonal_orthogonal_eq_closure,mem_orthogonal]
  intro y hy
  have f := (mem_orthogonal _ y).mp hy
  obtain ⟨c,rfl⟩ := R.gap y (fun i => f _ (subset_span (v (mem_range_self i))))
  have g := f x (subset_span p)
  rw [real_inner_smul_right] at g
  rw [(mul_eq_zero.mp g).resolve_right q,zero_smul,inner_zero_left]

theorem Rich.on_perp (R : Rich A w e) {W U : H →ₗᵢ[ℝ] K}
    (agree : ∀ i, W (A.v i) = U (A.v i))
    {x : H} (z : ⟪x,w⟫_ℝ = 0) : W x = U x := by
  have a : EqOn W U (range A.v) := by rintro _ ⟨i,rfl⟩; exact agree i
  have b : EqOn W U (span ℝ (range A.v) : Set H) := LinearMap.eqOn_span a
  exact b.closure W.continuous U.continuous (R.perp z)

theorem Rich.ext (R : Rich A w e) {W U : H →ₗᵢ[ℝ] K}
    (agree : ∀ i, W (A.v i) = U (A.v i))
    {x : H} (q : ⟪x,w⟫_ℝ ≠ 0) (eq : W x = U x) : W = U := by
  let s := insert x (range A.v)
  have d := R.full s (subset_insert _ _) (mem_insert _ _) q
  have a : EqOn W U s := by
    rintro _ (rfl|⟨i,rfl⟩)
    · exact eq
    · exact agree i
  exact DFunLike.coe_injective (Continuous.ext_on d W.continuous U.continuous
    (LinearMap.eqOn_span a))
end ModularTime.Three
