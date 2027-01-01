import SplitPathOrder
import SplitPathTail

/-! # Strong asymptotic composition for two microscopic finite ADM translations -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter Finset
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open SplitLimit

open Path

theorem D_dist (f : R) (j : ℕ) (t : ℝ) (x y : Space) :
    dist (D f j t x) (D f j t y) = dist x y := by
  rw [dist_eq_norm,←map_sub,D_norm,dist_eq_norm]

private theorem single_tail (f : R) (v : CellPoly) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      ‖(normalized embed f j ^ n) (embed v)‖ / (n.factorial:ℝ) < ε := by
  filter_upwards [mixed_tail f f v hε] with n hn
  filter_upwards [hn] with j hj
  let F (k : ℕ) := ‖((normalized embed f j ^ (n-k)) * (normalized embed f j ^ k))
        (embed v)‖ / (((n-k).factorial:ℝ) * (k.factorial:ℝ))
  have he := (single_le_sum (f:=F) (fun k _ => by unfold F; positivity)
    (show 0 ∈ range (n+1) by simp)).trans_lt hj
  simpa only [F,Nat.sub_zero,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one] using he

private theorem three_steps {X : Type} [PseudoMetricSpace X] {x y z w : X} {ε : ℝ}
    (h₁ : dist x y < ε/3) (h₂ : dist y z < ε/3) (h₃ : dist w z < ε/3) :
    dist x w < ε := by
  rw [dist_comm w z] at h₃
  exact (dist_triangle4 x y z w).trans_lt (by linarith)

theorem compose_embed (f g : R) (v : CellPoly) :
    Tendsto (fun j => ‖D f j 1 (D g j 1 (embed v)) - D (f+g) j 1 (embed v)‖)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨n,hn₁,hn₂⟩ := ((mixed_tail f g v he).and (single_tail (f+g) v he)).exists
  have ht := (section_limit f g n v).norm
  rw [norm_zero] at ht
  filter_upwards [hn₁,hn₂,ht.eventually_lt_const he] with j hj₁ hj₂ hj₃
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),←dist_eq_norm,dist_comm]
  refine three_steps (y:=sectionOp (normalized embed (f+g) j) n (embed v))
    (z:=triangle (normalized embed f j) (normalized embed g j) n (embed v)) ?_ ?_ ?_
  · rw [dist_eq_norm]
    exact (section_error (D_law (f+g) j) (D_derivative (f+g) j) n (embed v)).trans_lt hj₂
  · rwa [dist_eq_norm]
  · rw [dist_eq_norm]
    exact (triangle_error (D_law f j) (D_law g j) (D_derivative f j)
      (D_derivative g j) n (embed v)).trans_lt hj₁

/-- On every fixed Hilbert vector, the two transitions agree in norm in the limit
with the transition for the sum of the lapses. -/
theorem compose (f g : R) (x : Space) :
    Tendsto (fun j => ‖D f j 1 (D g j 1 x) - D (f+g) j 1 x‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨v,hv⟩ := realizes.dense.exists_dist_lt x he
  filter_upwards [(compose_embed f g v).eventually_lt_const he] with j hj
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),←dist_eq_norm]
  refine three_steps (y:=D f j 1 (D g j 1 (embed v))) (z:=D (f+g) j 1 (embed v)) ?_ ?_ ?_
  · rwa [D_dist,D_dist]
  · rwa [dist_eq_norm]
  · rwa [D_dist]

#print axioms D_dist
#print axioms compose_embed
#print axioms compose
end ADM.Split.Finite
