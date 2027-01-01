import ClockFlow.Detuning
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Compress a bounded resolvent, never the unbounded energy operator.
Keep the given test vectors and responses. Coercivity of the finite
operator is proved, so all compressed responses are unique. -/
noncomputable section
namespace ClockFlow.Compression
open Module Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : End ℝ E} {x y : E} {z : ℝ}

def positive (K : End ℝ E) := ∀ x, x ≠ 0 → 0 < inner ℝ x (K x)
def solve (K : End ℝ E) (z : ℝ) (x y : E) := y+z • K y = K x

theorem positive.inject (p : positive K) : Function.Injective K := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra n
  have r := p x n
  rw [hx,inner_zero_right] at r
  exact lt_irrefl _ r

theorem positive.unique (p : positive K) (h : 0 ≤ z) (x : E)
    [FiniteDimensional ℝ E] : ∃! y, solve K z x y := by
  let T : End ℝ E := 1+z • K
  have a : positive T := by
    intro y hy
    change 0 < inner ℝ y (y+z • K y)
    rw [inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hy)) (mul_nonneg h (p y hy).le)
  obtain ⟨y,e⟩ := LinearMap.injective_iff_surjective.mp a.inject (K x)
  exact ⟨y,e,fun _ k => a.inject ((show T _ = K x from k).trans e.symm)⟩

variable (S : Submodule ℝ E) [FiniteDimensional ℝ S]

def shrink (K : End ℝ E) : End ℝ S :=
  S.orthogonalProjection.toLinearMap.comp (K.comp S.subtype)

theorem matrix_element (K : End ℝ E) (u v : S) :
    inner ℝ u (shrink S K v) = inner ℝ (u:E) (K v) :=
  inner_orthogonalProjection_eq_of_mem_left _ _

theorem positive.shrink_pos (p : positive K) : positive (shrink S K) := by
  intro u n
  rw [matrix_element]
  exact p _ (fun z => n (Subtype.ext z))

theorem symmetric (h : K.IsSymmetric) : (shrink S K).IsSymmetric := by
  intro u v
  rw [real_inner_comm,matrix_element,matrix_element,← h,real_inner_comm]

theorem preserve (x y : S) (h : solve K z (x:E) y) : solve (shrink S K) z x y := by
  have q := congrArg S.orthogonalProjection h
  rw [map_add,map_smul,orthogonalProjection_mem_subspace_eq_self] at q
  exact q

theorem eigen (x : S) (h : K x = z • (x:E)) : shrink S K x = z • x := by
  change S.orthogonalProjection (K x) = _
  rw [h,map_smul,orthogonalProjection_mem_subspace_eq_self]

theorem cap (x y : S)
    (h : ∀ v, inner ℝ v (x:E) = 0 → inner ℝ v (K v) ≤ z*‖v‖^2)
    (q : inner ℝ y x = 0) : inner ℝ y (shrink S K y) ≤ z*‖y‖^2 := by
  rw [matrix_element]
  exact h y q

end ClockFlow.Compression
