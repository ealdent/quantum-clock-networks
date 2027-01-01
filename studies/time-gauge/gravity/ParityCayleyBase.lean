import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
The Cayley equation for a symmetric graph, in the sign convention
`U (x - i b y) = x + i b y`. No closedness or boundedness is required of the
starting operator. The parameter is real throughout.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000

/-- A densely defined symmetric operator odd under a unitary involution. -/
structure Data (A : LinearPMap ℂ E E) (P : E ≃ₗᵢ[ℂ] E) : Prop where
  dense : Dense (A.domain : Set E)
  symm : A.IsFormalAdjoint A
  invol : ∀ x, P (P x) = x
  odd : ∀ x : A.domain, (P x.val, -(P (A x))) ∈ A.graph

def z (b : ℝ) : ℂ := Complex.I * (b : ℂ)

@[simp] theorem z_zero : z 0 = 0 := by simp [z]
@[simp] theorem z_one : z 1 = Complex.I := by simp [z]
@[simp] theorem z_neg (b : ℝ) : z (-b) = -z b := by simp [z]
@[simp] theorem conj_z (b : ℝ) : conj (z b) = -z b := by simp [z]
theorem z_ne {b : ℝ} (hb : b ≠ 0) : z b ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb)

/-- The graph relation determined by a unitary and a real scale. -/
def Matches (U : E ≃ₗᵢ[ℂ] E) (b : ℝ) (x y : E) : Prop :=
  U (x - z b • y) = x + z b • y

theorem inner_diff (b : ℝ) (x y u v : E) :
    ⟪x - z b • y, u - z b • v⟫_ℂ - ⟪x + z b • y, u + z b • v⟫_ℂ =
    (2 * z b) * (⟪y,u⟫_ℂ - ⟪x,v⟫_ℂ) := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_z]
  ring

theorem inner_eq (b : ℝ) {x y u v : E} (h : ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ) :
    ⟪x - z b • y, u - z b • v⟫_ℂ = ⟪x + z b • y, u + z b • v⟫_ℂ := by
  apply sub_eq_zero.mp
  rw [inner_diff, h, sub_self, mul_zero]

theorem Matches.symmetry {U : E ≃ₗᵢ[ℂ] E} {b : ℝ} {x y u v : E} (h : Matches U b x y)
    (g : Matches U b u v) (hb : b ≠ 0) : ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show 2 * z b * (⟪y,u⟫_ℂ - ⟪x,v⟫_ℂ) = 0 from ?_)).resolve_left
    (mul_ne_zero two_ne_zero (z_ne hb))
  unfold Matches at h g
  rw [← inner_diff, ← h, ← g, U.inner_map_map, sub_self]

/-- Explicit inverse of the graph rotation for any nonzero real scale. -/
theorem decompose (U : E ≃ₗᵢ[ℂ] E) {b : ℝ} (hb : b ≠ 0) (w : E) :
    ∃ x y, Matches U b x y ∧ x - z b • y = w ∧ x + z b • y = U w := by
  let x := (1/2 : ℂ) • (w + U w)
  let y := (1/(2*z b) : ℂ) • (U w - w)
  have hz : z b * (1 / (2 * z b)) = 1/2 := by field_simp [z_ne hb]
  have ha : x - z b • y = w := by
    dsimp only [x, y]
    rw [smul_smul, hz]
    module
  have hc : x + z b • y = U w := by
    dsimp only [x, y]
    rw [smul_smul, hz]
    module
  exact ⟨x, y, by unfold Matches; rw [ha, hc], ha, hc⟩

/-- The Cayley relation at scale one, retained as a submodule until its vertical
fiber is known to vanish. -/
def inverseGraph (U : E ≃ₗᵢ[ℂ] E) : Submodule ℂ (E × E) where
  carrier := {p | Matches U 1 p.1 p.2}
  zero_mem' := by change Matches U 1 0 0; simp [Matches]
  add_mem' := by
    rintro ⟨x, y⟩ ⟨u, v⟩ (hx : Matches U 1 x y) (hu : Matches U 1 u v)
    change U ((x+u) - z 1 • (y+v)) = x+u + z 1 • (y+v)
    unfold Matches at hx hu
    rw [smul_add, show x+u - (z 1 • y + z 1 • v) =
      (x-z 1 • y) + (u-z 1 • v) by abel, map_add, hx, hu]
    abel
  smul_mem' := by
    rintro c ⟨x, y⟩ (hx : Matches U 1 x y)
    change U (c • x - z 1 • (c • y)) = c • x + z 1 • (c • y)
    unfold Matches at hx
    rw [smul_comm (z 1) c, ← smul_sub, map_smul, hx, smul_add]

#print axioms Matches.symmetry
#print axioms decompose
end ParityCayley
