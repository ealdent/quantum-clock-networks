import Packet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- Exact gravitational waves that are the same everywhere in space, in the full
   theory of general relativity. Their energy is the curvature of space. -/
namespace Shapes
open Packet

/-- The three stretch factors g = exp(2β). They multiply to one, so that the
    volume stays the same. The numbers x 0 and x 1 are the two amplitudes. -/
noncomputable def g₁ (x : Shape 2) : ℝ := Real.exp (2 * (x 0 + Real.sqrt 3 * x 1))
noncomputable def g₂ (x : Shape 2) : ℝ := Real.exp (2 * (x 0 - Real.sqrt 3 * x 1))
noncomputable def g₃ (x : Shape 2) : ℝ := Real.exp (2 * (-2 * x 0))

/-- Minus the curvature of space for the volume one. The numbers a, b, c say
    which kind of space it is. -/
noncomputable def bent (a b c : ℝ) (x : Shape 2) : ℝ :=
  1 / 2 * ((a * g₁ x) ^ 2 + (b * g₂ x) ^ 2 + (c * g₃ x) ^ 2 - 2 * (a * g₁ x * (b * g₂ x) + b * g₂ x * (c * g₃ x) + c * g₃ x * (a * g₁ x)))

/-- The kinds of space: flat (I), one direction twisted (II), a standing or
    running wave (VI and VII), an open space (VIII) and a closed one (IX). -/
def kinds : Set (ℝ × ℝ × ℝ) := {(0, 0, 0), (1, 0, 0), (1, -1, 0), (1, 1, 0), (1, 1, -1), (1, 1, 1)}

theorem smooth (a b c : ℝ) : ContDiff ℝ 2 (bent a b c) := by
  have p : ∀ i : Fin 2, ContDiff ℝ 2 fun x : Shape 2 => x i := fun i => (EuclideanSpace.proj i : Shape 2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 g₁ := (contDiff_const.mul ((p 0).add (contDiff_const.mul (p 1)))).exp
  have h2 : ContDiff ℝ 2 g₂ := (contDiff_const.mul ((p 0).sub (contDiff_const.mul (p 1)))).exp
  have h3 : ContDiff ℝ 2 g₃ := (contDiff_const.mul (contDiff_const.mul (p 0))).exp
  have k1 := contDiff_const (c := a) |>.mul h1
  have k2 := contDiff_const (c := b) |>.mul h2
  have k3 := contDiff_const (c := c) |>.mul h3
  exact contDiff_const.mul (((k1.pow 2).add (k2.pow 2)).add (k3.pow 2) |>.sub (contDiff_const.mul (((k1.mul k2).add (k2.mul k3)).add (k3.mul k1))))

theorem unit (x : Shape 2) : g₁ x * g₂ x * g₃ x = 1 := by
  rw [g₁, g₂, g₃, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; ring_nf

/-- The closed space, with the factors in order. -/
theorem closed {u v z : ℝ} (z0 : 0 < z) (zu : z ≤ u) (uv : u ≤ v) (h : u * v * z = 1) : -(5 / 2) ≤ 1 / 2 * (u ^ 2 + v ^ 2 + z ^ 2 - 2 * (u * v + v * z + z * u)) := by
  have u0 : 0 < u := by linarith
  have v0 : 0 < v := by linarith
  have z1 : z ≤ 1 := by
    by_contra n
    push_neg at n
    have : 1 < u * v := by nlinarith
    nlinarith
  have zu1 : z * u ≤ 1 := by
    by_contra n
    push_neg at n
    have a1 : z * u ≤ z * v := mul_le_mul_of_nonneg_left uv z0.le
    have a2 : z * u ≤ u * v := by nlinarith
    have b : 1 < (z * u) * (z * v) := by nlinarith
    have e : (z * u) * (z * v) * (u * v) = (u * v * z) ^ 2 := by ring
    rw [h] at e
    nlinarith
  nlinarith [sq_nonneg (v - u - 1), mul_nonneg (sub_nonneg.mpr uv) (sub_nonneg.mpr z1), sq_nonneg z]

/-- **The energy of each kind is bounded from below.** Except for the closed
    space it is never negative. -/
theorem above {a b c : ℝ} (h : (a, b, c) ∈ kinds) (x : Shape 2) : -(5 / 2) ≤ bent a b c x ∧ ((a, b, c) ≠ (1, 1, 1) → 0 ≤ bent a b c x) := by
  have p1 : 0 < g₁ x := Real.exp_pos _
  have p2 : 0 < g₂ x := Real.exp_pos _
  have p3 : 0 < g₃ x := Real.exp_pos _
  have u := unit x
  unfold bent
  generalize g₁ x = X at *
  generalize g₂ x = Y at *
  generalize g₃ x = Z at *
  simp only [kinds, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  have pos : 0 ≤ 1 / 2 * ((a * X) ^ 2 + (b * Y) ^ 2 + (c * Z) ^ 2 - 2 * (a * X * (b * Y) + b * Y * (c * Z) + c * Z * (a * X))) ∨ (a = 1 ∧ b = 1 ∧ c = 1) := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left; norm_num
    · left; nlinarith [sq_nonneg X]
    · left; nlinarith [sq_nonneg (X + Y)]
    · left; nlinarith [sq_nonneg (X - Y)]
    · left; nlinarith [sq_nonneg (X - Y), mul_pos p1 p3, mul_pos p2 p3, sq_nonneg Z]
    · right; exact ⟨rfl, rfl, rfl⟩
  rcases pos with q | ⟨rfl, rfl, rfl⟩
  · exact ⟨by linarith, fun _ => q⟩
  · refine ⟨?_, fun n => absurd rfl n⟩
    simp only [one_mul]
    rcases le_total X Y with h1 | h1 <;> rcases le_total Y Z with h2 | h2 <;> rcases le_total X Z with h3 | h3
    · have := closed p1 h1 h2 (by linarith : Y * Z * X = 1); linarith
    · have := closed p1 h1 h2 (by linarith : Y * Z * X = 1); linarith
    · have := closed p1 h3 h2 (by linarith : Z * Y * X = 1); linarith
    · have := closed p3 h3 h1 (by linarith : X * Y * Z = 1); linarith
    · have := closed p2 h1 h3 (by linarith : X * Z * Y = 1); linarith
    · have := closed p2 h2 h3 (by linarith : Z * X * Y = 1); linarith
    · have := closed p3 h2 h1 (by linarith : Y * X * Z = 1); linarith
    · have := closed p3 h2 h1 (by linarith : Y * X * Z = 1); linarith

#print axioms smooth
#print axioms unit
#print axioms closed
#print axioms above
end Shapes
