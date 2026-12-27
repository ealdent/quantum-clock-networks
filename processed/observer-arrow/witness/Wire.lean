import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/- Real coordinates also cover complex matrices by splitting real and imaginary
   parts. The two anticommuting signs A and B are normalized partial strings.
   G is the real orthogonal operator -i times total Y parity. -/
noncomputable section
open scoped InnerProductSpace
namespace ObserverWire

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable (A B G : E →ₗ[ℝ] E) (a b : ℝ)

def sign : E →ₗ[ℝ] E := a • A + b • B

theorem clifford (x : E)
    (aa : A (A x) = x) (bb : B (B x) = x)
    (ab : A (B x) = -B (A x)) (unit : a^2+b^2=1) :
    sign A B a b (sign A B a b x) = x := by
  simp only [sign, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    aa, bb, ab]
  calc
    _ = (a^2+b^2) • x := by module
    _ = x := by rw [unit,one_smul]

theorem anti (x : E) (aa : A (A x) = x) (ab : A (B x) = -B (A x)) :
    A (sign A B a b x) + sign A B a b (A x) = (2*a) • x := by
  simp only [sign, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    aa, ab]
  module

theorem branch (x : E) (aa : A (A x) = x)
    (ab : A (B x) = -B (A x)) (e : sign A B a b x = x) :
    (1/2 : ℝ) • (A x + sign A B a b (A x)) = a • x := by
  have h := anti A B a b x aa ab
  rw [e] at h
  rw [h]
  module

theorem flip (x : E) (ga : ∀ y, A (G y) = -G (A y))
    (gb : ∀ y, B (G y) = -G (B y)) (e : sign A B a b x = x) :
    sign A B a b (G x) = -G x := by
  calc
    _ = -G (sign A B a b x) := by
      simp only [sign, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        ga, gb]
      module
    _ = _ := by rw [e]

/-- An exact opposite-sign comparison. Its entire successful component is
    a times the prescribed partner, regardless of degeneracy. -/
theorem matched (x : E) (aa : A (A x) = x) (ab : A (B x) = -B (A x))
    (ga : ∀ y, A (G y) = -G (A y)) (gb : ∀ y, B (G y) = -G (B y))
    (e : sign A B a b x = x) :
    (1/2 : ℝ) • (G (A x) - sign A B a b (G (A x))) = a • G x := by
  have h := congrArg G (branch A B a b x aa ab e)
  simp only [map_smul, map_add] at h
  rw [← h]
  simp only [sign, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, ga, gb]
  module

theorem involution (x : E) (aa : A (A x) = x)
    (ga : ∀ y, A (G y) = -G (A y)) (gg : ∀ y, G (G y) = -y) :
    G (A (G (A x))) = x := by rw [ga, map_neg, gg, aa, neg_neg]

theorem partner (x : E) (ga : ∀ y, A (G y) = -G (A y))
    (gg : ∀ y, G (G y) = -y) : G (A (G x)) = A x := by
  rw [ga, map_neg, gg, neg_neg]

theorem bound (x : ℝ) (ha : 0 ≤ a) (unit : a^2+b^2=1)
    (ball : x^2+b^2 ≤ 1) : (1-(a*x+b*b))/2 ≤ a^2 := by
  have k : -a ≤ x := by nlinarith
  nlinarith

theorem integrated (h : E →ₗ[ℝ] E) (p q r s : ℝ)
    (y : E) (u : E) (v : E)
    (eq1 : h u - A u = p • y) (eq2 : h v - A v = q • y)
    (cancel : r*p+s*q=0) : h (r • u+s • v) = A (r • u+s • v) := by
  apply sub_eq_zero.mp
  calc
    _ = r • (h u-A u) + s • (h v-A v) := by
      simp only [map_add, map_smul]
      module
    _ = 0 := by rw [eq1,eq2,← mul_smul,← mul_smul,← add_smul,cancel,zero_smul]

theorem stationary (n : ℕ) (H : E →ₗ[ℝ] E) (z : ℕ → E →ₗ[ℝ] E)
    (x : E) (d : ℕ → E) (lo : d 0 = 0) (hi : d n = 0)
    (row : ∀ i < n, H (z i x) - z i (H x) = d (i+1) - d i) :
    H (∑ i ∈ Finset.range n, z i x) = ∑ i ∈ Finset.range n, z i (H x) := by
  apply sub_eq_zero.mp
  rw [map_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range n, (d (i+1)-d i) :=
      Finset.sum_congr rfl (fun i h => row i (Finset.mem_range.mp h))
    _ = 0 := by rw [Finset.sum_range_sub, lo, hi, sub_zero]

section Geometry
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem visibility (x y : V) (T : V →ₗ[ℝ] V)
    (xx : ⟪x,x⟫_ℝ = 1) (yy : ⟪y,y⟫_ℝ = 1) (xy : ⟪x,y⟫_ℝ = a)
    (sym : ∀ u v, ⟪T u,v⟫_ℝ = ⟪u,T v⟫_ℝ)
    (norm : ∀ v, ⟪T v,T v⟫_ℝ ≤ ⟪v,v⟫_ℝ)
    (unit : a^2+b^2=1) :
    (⟪x,T x⟫_ℝ - ⟪y,T y⟫_ℝ)^2 ≤ 4*b^2 := by
  have h : ⟪x+y,T (x-y)⟫_ℝ = ⟪x,T x⟫_ℝ-⟪y,T y⟫_ℝ := by
    rw [map_sub, inner_add_left, inner_sub_right, inner_sub_right, ← sym x y,
      real_inner_comm (T x) y]
    ring
  have p : ⟪x+y,x+y⟫_ℝ = 2+2*a := by
    rw [inner_add_left, inner_add_right, inner_add_right, xx, yy, xy, real_inner_comm x y, xy]
    ring
  have m : ⟪x-y,x-y⟫_ℝ = 2-2*a := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, xx, yy, xy, real_inner_comm x y, xy]
    ring
  have t := real_inner_mul_inner_self_le (x+y) (T (x-y))
  have g := mul_le_mul_of_nonneg_left (norm (x-y)) (real_inner_self_nonneg (x := x+y))
  rw [h,p] at t
  rw [p,m] at g
  nlinarith

end Geometry

#print axioms clifford
#print axioms anti
#print axioms branch
#print axioms flip
#print axioms matched
#print axioms involution
#print axioms partner
#print axioms bound
#print axioms integrated
#print axioms stationary
#print axioms visibility
end ObserverWire
