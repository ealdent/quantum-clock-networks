import SliceWaveSharpScatter

/-! # Removing the zero mode reverses the local skew form -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

namespace Bounded
open Particles (Occ H E j space time evolution rot project fixed ground vacuum)
open scoped InnerProduct
open ContinuousLinearMap

open LocalAction.Torus (chord)
variable {δ r t : ℝ} {x y : X} {a b : Momentum → ℂ}

theorem scatter_link (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2))
    (hl : Summable (link a b)) (v w : E) :
    ⟪scatter a ha v,scatter b hb w⟫_ℂ =
      ((∑' k, link a b k)-link a b 0) * ⟪v,w⟫_ℂ := by
  refine tendsto_nhds_unique ((scatter_limit ha v).inner (𝕜:=ℂ) (scatter_limit hb w)) ?_
  have h0 := hasSum_ite_eq (0:Momentum) (link a b 0)
  have h : HasSum (fun k => if k = 0 then 0 else link a b k)
      ((∑' k, link a b k)-link a b 0) := by
    refine (hl.hasSum.sub h0).congr_fun fun k => ?_
    by_cases hk : k = 0 <;> simp [hk]
  simp only [packet_inner]
  exact h.mul_const _

def tail (t δ : ℝ) (x : X) : E →L[ℂ] H :=
  if h : 0 < δ ∧ δ ≤ 1 then scatter _ (amplitude_sum h.1 h.2 t x) else 0

theorem tail_eq (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    tail t δ x = scatter _ (amplitude_sum hd hu t x) := dif_pos ⟨hd,hu⟩

theorem tail_norm (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) : ‖tail t δ x‖ ≤ bound / δ := by
  rw [tail_eq hd hu]
  apply opNorm_le_bound _ (div_nonneg bound_pos.le hd.le)
  intro v
  refine (scatter_bound (amplitude_sum hd hu t x) v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simp only [amplitude_sq]
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg bound_pos.le hd.le,budget hd hu⟩

theorem tail_project (t δ : ℝ) (x : X) (v : E) : project (tail t δ x v) = 0 := by
  unfold tail
  split
  · rename_i h
    refine ((scatter_sum (amplitude_sum h.1 h.2 t x) v).mapL project).unique
      (hasSum_zero.congr_fun fun k => ?_)
    rw [ray]
    split
    · exact map_zero _
    · rename_i hk
      rw [map_smul,site_killed hk,smul_zero]
  simp

theorem tail_pair (hd : 0 < δ) (hu : δ ≤ 1)
    (h : δ + |t-r|/2 < chord x y) (v w : E) :
    ⟪tail r δ x v,tail t δ y w⟫_ℂ - ⟪tail t δ y v,tail r δ x w⟫_ℂ =
      -(Complex.I * (Real.sin (t-r):ℂ)) * ⟪v,w⟫_ℂ := by
  have hz := (skew_local hd hu h).tsum_eq
  unfold skew at hz
  rw [(link_sum hd hu r t x y).tsum_sub (link_sum hd hu t r y x),sub_eq_zero] at hz
  rw [tail_eq hd hu,tail_eq hd hu,scatter_link _ _ (link_sum hd hu r t x y),
    scatter_link _ _ (link_sum hd hu t r y x),hz]
  simp only [link,amplitude_zero hd hu]
  rw [← skew_zero_mode]
  ring

theorem tail_space (t δ : ℝ) (d x : X) (v : E) :
    space d (tail t δ x v) = tail t δ (d+x) v := by
  unfold tail
  split
  · rename_i h
    refine (((scatter_sum (amplitude_sum h.1 h.2 t x) v).mapL
      (space d).toContinuousLinearMap).congr_fun ?_).unique
      (scatter_sum (amplitude_sum h.1 h.2 t (d+x)) v)
    intro k
    rw [LinearIsometry.coe_toContinuousLinearMap,ray,ray]
    split
    · rw [map_zero]
    rw [amplitude_move,map_smul,site_space,smul_smul,mul_comm]
  simp

theorem tail_time (r t δ : ℝ) (x : X) (v : E) :
    time (-r) (tail t δ x v) = tail (r+t) δ x (reducedTime (-r) v) := by
  unfold tail
  split
  · rename_i h
    refine (((scatter_sum (amplitude_sum h.1 h.2 t x) v).mapL
      (time (-r)).toContinuousLinearMap).congr_fun ?_).unique
      (scatter_sum (amplitude_sum h.1 h.2 (r+t) x) _)
    intro k
    rw [LinearIsometry.coe_toContinuousLinearMap,ray,ray]
    split
    · rw [map_zero]
    rw [amplitude_evolve,map_smul,site_time,smul_smul,mul_comm]
  simp

#print axioms tail_norm
#print axioms tail_project
#print axioms tail_pair
#print axioms tail_time
#print axioms tail_space
end Bounded
end ADM.Slice.WaveSharp
