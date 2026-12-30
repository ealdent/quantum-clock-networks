import ParityCayleyPowers
import Mathlib.Tactic.LinearCombination

/-!
The raw scale here is `b`. The associated physical time for the convention
`exp(-i t A)` is `-2b`. A common refinement compares arbitrary positive step
counts without a preferred sequence of subdivisions.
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

def approximant (b : ℝ) (n : ℕ) : E ≃ₗᵢ[ℂ] E :=
  repeated (h.cayley (b/n)) n

theorem approximant_apply (b : ℝ) (n : ℕ) (x : E) :
    h.approximant b n x = (h.cayley (b/n))^[n] x := repeated_apply _ _ _

@[simp] theorem approximant_one (b : ℝ) (x : E) :
    h.approximant b 1 x = h.cayley b x := by simp [h.approximant_apply]

theorem approximant_bound (b : ℝ) {n : ℕ} (hn : 0 < n) {x y : E}
    (hxy : (x,y) ∈ h.op.graph) :
    dist (h.approximant b n x) x ≤ 2 * |b| * ‖y‖ := by
  rw [h.approximant_apply]
  apply (iterate_le (h.cayley _).isometry _ x).trans
  rw [dist_eq_norm]
  apply (mul_le_mul_of_nonneg_left (h.change_le _ hxy) (Nat.cast_nonneg n)).trans
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_eq
  rw [abs_div, abs_of_pos hp]
  field_simp

theorem approximant_error (b : ℝ) {n : ℕ} (hn : 0 < n) {x y w : E}
    (hxy : (x,y) ∈ h.op.graph) (hyw : (y,w) ∈ h.op.graph) :
    dist (h.approximant b n x) (x + (2*z b) • y) ≤ 2 * b^2 * ‖w‖ := by
  rw [h.approximant_apply, dist_eq_norm, ← sub_sub]
  have ht : (n:ℝ) * (b/n) = b := mul_div_cancel₀ b (by exact_mod_cast hn.ne')
  have hz : 2 * (n:ℂ) * z (b/n) = 2*z b := by
    rw [z, z]
    have hf : (n:ℂ) * ((b/(n:ℝ) : ℝ) : ℂ) = (b:ℂ) := by exact_mod_cast ht
    linear_combination 2*Complex.I*hf
  have he := h.quadratic_error (b/n) hxy hyw n
  rwa [ht, hz] at he

theorem approx_one_step (b : ℝ) {m : ℕ} (hm : 0 < m) {x y w : E}
    (hxy : (x,y) ∈ h.op.graph) (hyw : (y,w) ∈ h.op.graph) :
    dist (h.approximant b m x) (h.cayley b x) ≤ 4 * b^2 * ‖w‖ := by
  apply (dist_triangle _ (x+(2*z b) • y) _).trans
  have ht := h.approximant_error b (show 0 < 1 by decide) hxy hyw
  rw [h.approximant_one, dist_comm] at ht
  linarith [h.approximant_error b hm hxy hyw]

theorem refinement (b : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {x y w : E}
    (hxy : (x,y) ∈ h.op.graph) (hyw : (y,w) ∈ h.op.graph) :
    dist (h.approximant b (m*n) x) (h.approximant b n x) ≤ (4*b^2*‖w‖) / n := by
  have hc : Function.Commute (h.approximant (b/n) m) (h.cayley (b/n)) := by
    intro v
    rw [h.approximant_apply, h.approximant_apply]
    exact (h.commute _ _).iterate_left m v
  have ht := commute_bound (h.approximant (b/n) m).isometry (h.cayley (b/n)).isometry hc n x
  have hi : (h.approximant (b/n) m)^[n] x = h.approximant b (m*n) x := by
    have hf : ⇑(h.approximant (b/n) m) = (h.cayley (b/n/m))^[m] :=
      funext (h.approximant_apply _ _)
    rw [hf, h.approximant_apply, ← Function.iterate_mul, Nat.cast_mul, mul_comm (m:ℝ),
      div_div]
  rw [hi, ← h.approximant_apply] at ht
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left (h.approx_one_step _ hm hxy hyw) (Nat.cast_nonneg n)).trans
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_eq
  field_simp

theorem cauchy_core (b : ℝ) {x y w : E}
    (hxy : (x,y) ∈ h.op.graph) (hyw : (y,w) ∈ h.op.graph) :
    CauchySeq (fun n : ℕ => h.approximant b n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0:ℕ)).and
      ((tendsto_const_div_atTop_nhds_zero_nat (4*b^2*‖w‖)).eventually
        (gt_mem_nhds (half_pos hε))))
  refine ⟨N, ?_⟩
  intro m hm n hn
  obtain ⟨hm₁, hm₂⟩ := hN m hm
  obtain ⟨hn₁, hn₂⟩ := hN n hn
  have h₁ := (h.refinement b hn₁ hm₁ hxy hyw).trans_lt hm₂
  have h₂ := (h.refinement b hm₁ hn₁ hxy hyw).trans_lt hn₂
  rw [mul_comm, dist_comm] at h₁
  exact (dist_triangle _ _ _).trans_lt (add_halves ε ▸ add_lt_add h₁ h₂)

theorem cauchy (b : ℝ) (x : E) : CauchySeq (fun n : ℕ => h.approximant b n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨u, hu⟩ := h.smoothTwice_dense.exists_dist_lt x (show 0 < ε/3 by linarith)
  obtain ⟨y, w, hxy, hyw⟩ := h.smoothTwice_graph u
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (h.cauchy_core b hxy hyw) (ε/3) (by linarith)
  refine ⟨N, ?_⟩
  intro m hm n hn
  let v := h.smoothOnce (h.smoothOnce u)
  have hv : dist x v < ε/3 := hu
  have ht : dist (h.approximant b m v) (h.approximant b n v) < ε/3 := hN m hm n hn
  apply (dist_triangle4 _ (h.approximant b m v) (h.approximant b n v) _).trans_lt
  rw [(h.approximant b m).isometry.dist_eq, (h.approximant b n).isometry.dist_eq, dist_comm v x]
  linarith

end Data

#print axioms Data.refinement
#print axioms Data.cauchy
end ParityCayley
