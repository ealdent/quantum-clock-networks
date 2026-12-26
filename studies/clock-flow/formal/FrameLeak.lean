import ClockFlow.Decay

/-! Compare two occupied frames at a common reading. Averaging the
two first-order equations cancels the symmetric part of the visible
interaction. All missing norm is charged to the orthogonal component. -/
noncomputable section
namespace ClockFlow.Transport
open Module Real
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def Overlap (L V : G →ₗᵢ[ℝ] E) (Z : End ℝ G) :=
  ∀ u v, inner ℝ (L u) (V v) = inner ℝ u (Z v)

namespace Overlap
variable {L V : G →ₗᵢ[ℝ] E} {Z : End ℝ G}

theorem missing (h : Overlap L V Z) (v : G) :
    ‖V v-L (Z v)‖^2 = ‖v‖^2-‖Z v‖^2 := by
  rw [norm_sub_sq_real,real_inner_comm,h,real_inner_self_eq_norm_sq,L.norm_map,V.norm_map]
  ring

theorem contraction (h : Overlap L V Z) (v : G) : ‖Z v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sub_nonneg,← h.missing]
  exact sq_nonneg _

theorem exact (h : Overlap L V Z) (v : G) (e : ‖Z v‖ = ‖v‖) : V v = L (Z v) := by
  have q := h.missing v
  rw [e,sub_self] at q
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp q))

end Overlap

structure Frames (E G : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (m : ℝ) where
  L : G →ₗᵢ[ℝ] E
  J : G →ₗᵢ[ℝ] E
  V : G →ₗᵢ[ℝ] E
  I : G →ₗᵢ[ℝ] E
  Z : End ℝ G
  D : End ℝ G
  K : End ℝ G
  T : End ℝ E
  symm : T.IsSymmetric
  bounded : ∀ x, ‖T x‖ ≤ m*‖x‖
  visible : Overlap L V Z
  current : Overlap J I Z
  forward : ∀ u v, inner ℝ u (D v) = -inner ℝ (J u) (T (V v))
  backward : ∀ u v, inner ℝ u (D v) = inner ℝ (L u) (T (I v))
  predicted : ∀ u v, 2*inner ℝ u (K v) =
    inner ℝ (L u) (T (J v))-inner ℝ (J u) (T (L v))

namespace Frames
variable {m : ℝ} (f : Frames E G m)

theorem skew (u v : G) : inner ℝ u (f.K v) = -inner ℝ (f.K u) v := by
  have h := f.predicted v u
  rw [← f.symm,← f.symm (f.J v),real_inner_comm (f.J u),real_inner_comm (f.L u)] at h
  rw [real_inner_comm v (f.K u)]
  linarith [f.predicted u v]

theorem delta (u v : G) :
    2*inner ℝ u (f.D v-f.K (f.Z v)) =
      inner ℝ (f.L u) (f.T (f.I v-f.J (f.Z v))) -
      inner ℝ (f.J u) (f.T (f.V v-f.L (f.Z v))) := by
  rw [inner_sub_right,map_sub,map_sub,inner_sub_right,inner_sub_right]
  linarith [f.predicted u (f.Z v),f.forward u v,f.backward u v]

theorem speed (hm : 0 ≤ m) (v : G) :
    ‖f.D v-f.K (f.Z v)‖^2 ≤ m^2*(‖v‖^2-‖f.Z v‖^2) := by
  let u := f.D v-f.K (f.Z v)
  have y : ‖f.I v-f.J (f.Z v)‖ = ‖f.V v-f.L (f.Z v)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [f.visible.missing,f.current.missing]
  have q (U : G →ₗᵢ[ℝ] E) (x : E) :
      |inner ℝ (U u) (f.T x)| ≤ ‖u‖ * (m*‖x‖) := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [U.norm_map]
    exact mul_le_mul_of_nonneg_left (f.bounded x) (norm_nonneg _)
  have b := (abs_le.mp (q f.L (f.I v-f.J (f.Z v)))).2
  rw [y] at b
  have e := f.delta u v
  change 2 * inner ℝ u u = _ at e
  rw [real_inner_self_eq_norm_sq] at e
  have k : ‖u‖ ≤ m * ‖f.V v-f.L (f.Z v)‖ := by
    rcases (norm_nonneg u).eq_or_lt with z|z
    · rw [← z]; positivity
    apply le_of_mul_le_mul_left _ z
    linarith [(abs_le.mp (q f.J (f.V v-f.L (f.Z v)))).1]
  rw [← f.visible.missing,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) k 2

end Frames
end ClockFlow.Transport
