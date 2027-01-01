import ParityCayleyRefinement

/-!
A one-step defect bound for the time-addition identity implies an inverse
step-count bound after taking powers. This is a statement about approximating
the group, without imposing an additive law on the rational functions.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

namespace Data
variable [CompleteSpace E] (h : Data A P)

theorem local_sum_bound (a b : ℝ) {x y w : E}
    (hxy : (x,y) ∈ h.op.graph) (hyw : (y,w) ∈ h.op.graph) :
    dist (h.cayley a (h.cayley b x)) (h.cayley (a+b) x) ≤
      (2*a^2 + 2*b^2 + 4*|b| * |a| + 2*(a+b)^2) * ‖w‖ := by
  let r (u : ℝ) := h.cayley u x - x - (2*z u) • y
  have hr (u : ℝ) : ‖r u‖ ≤ 2 * u^2 * ‖w‖ := by
    simpa only [h.approximant_one, dist_eq_norm, ← sub_sub] using
      h.approximant_error u (show 0 < 1 by decide) hxy hyw
  let d := (2*z b) • (h.cayley a y - y)
  have hd : ‖d‖ ≤ 4 * |b| * |a| * ‖w‖ := by
    unfold d
    rw [norm_smul, norm_mul, norm_z, Complex.norm_ofNat]
    apply (mul_le_mul_of_nonneg_left (h.change_le a hyw) (by positivity : 0 ≤ 2*|b|)).trans
    apply le_of_eq
    ring
  have he : h.cayley a (h.cayley b x) - h.cayley (a+b) x =
      r a + h.cayley a (r b) + d - r (a+b) := by
    unfold r d
    rw [map_sub, map_sub, map_smul, show z (a+b) = z a + z b by simp [z, mul_add]]
    module
  rw [dist_eq_norm, he]
  have hb := norm_add_le (r a) (h.cayley a (r b))
  rw [(h.cayley a).norm_map] at hb
  linarith [norm_sub_le (r a + h.cayley a (r b) + d) (r (a+b)),
    norm_add_le (r a + h.cayley a (r b)) d, hr a, hr b, hr (a+b)]

theorem sum_bound (a b : ℝ) {n : ℕ} (hn : 0 < n) {x y w : E}
    (hxy : (x,y) ∈ h.op.graph) (hyw : (y,w) ∈ h.op.graph) :
    dist (h.approximant a n (h.approximant b n x)) (h.approximant (a+b) n x) ≤
      (2*a^2 + 2*b^2 + 4*|b| * |a| + 2*(a+b)^2) * ‖w‖ / n := by
  let U := h.cayley (a/n)
  let V := h.cayley (b/n)
  let W := h.cayley ((a+b)/n)
  have hc : Function.Commute (U ∘ V) W := fun v => by
    change U (V (W v)) = W (U (V v))
    rw [show V (W v) = W (V v) from h.commute _ _ v,
      show U (W (V v)) = W (U (V v)) from h.commute _ _ (V v)]
  have ht := commute_bound (U.isometry.comp V.isometry) W.isometry hc n x
  have he : Function.Commute U V := h.commute _ _
  rw [he.comp_iterate, Function.comp_apply, Function.comp_apply] at ht
  rw [h.approximant_apply, h.approximant_apply, h.approximant_apply]
  apply ht.trans
  have hs := h.local_sum_bound (a/n) (b/n) hxy hyw
  rw [← add_div] at hs
  apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)).trans
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_eq
  rw [abs_div, abs_div, abs_of_pos hp]
  field_simp

end Data
#print axioms Data.sum_bound
end ParityCayley
