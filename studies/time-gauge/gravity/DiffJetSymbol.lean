import DiffJetModes

/-! # On every real Fourier mode the derivative has the elliptic multiplier -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

theorem cosine_eight (a c : ℝ) :
    iteratedDeriv 8 (fun t : ℝ => Real.cos (a + c*t)) 0 = c^8 * Real.cos a := by
  have hs : ContDiff ℝ 8 (fun t : ℝ => Real.cos (a+t)) :=
    (contDiff_const.add contDiff_id).cos
  have h8 : iteratedDeriv 8 Real.cos = Real.cos := by
    simpa only [show 2*4 = 8 from rfl,show (-1 : ℝ → ℝ)^4 = 1 by
      ext z; norm_num,one_mul] using Real.iteratedDeriv_even_cos 4
  have h := congrFun (iteratedDeriv_comp_const_mul hs c) 0
  simp only [iteratedDeriv_comp_const_add,h8,mul_zero,add_zero] at h
  exact h

theorem mode_axis (k : Frequency) (θ : ℝ) (w x : Point) (i : Fin 3) :
    iteratedFDeriv ℝ 8 (vector (mode k θ w)) x (fun _ => TorusSpace.axis i) =
      (k i : ℝ)^8 • vector (mode k θ w) x := by
  have h : ContDiffAt ℝ 8 (vector (mode k θ w)) x :=
    (vector_smooth _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [← on_line h]
  simp_rw [vector_mode,phase_line]
  let L : ℝ →L[ℝ] Point := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  let r := fun t : ℝ => Real.cos (phase k θ x + (k i : ℝ)*t)
  have hr : ContDiffAt ℝ 8 r 0 :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).cos
  change iteratedFDeriv ℝ 8 (L ∘ r) 0 (fun _ => 1) = _
  rw [L.iteratedFDeriv_comp_left hr le_rfl]
  change iteratedDeriv 8 r 0 • w = _
  rw [show iteratedDeriv 8 r 0 = (k i : ℝ)^8 * Real.cos (phase k θ x) from
    cosine_eight _ _,mul_smul]

def symbol (k : Frequency) : ℝ := ∑ i, (k i : ℝ)^8

def multiplier (k : Frequency) : ℝ := if k = 0 then 1 else symbol k

theorem axes_mode (k : Frequency) (θ : ℝ) (w x : Point) :
    axes (iteratedFDeriv ℝ 8 (vector (mode k θ w)) x) =
      symbol k • vector (mode k θ w) x := by
  rw [axes_apply,symbol,sum_smul]
  exact sum_congr rfl (fun i _ => mode_axis k θ w x i)

theorem multiplier_pos (k : Frequency) : 0 < multiplier k := by
  by_cases hk : k = 0
  · rw [multiplier,if_pos hk]; exact zero_lt_one
  obtain ⟨i,hi⟩ := has_frequency hk
  rw [multiplier,if_neg hk,symbol]
  have e (j : Fin 3) : 0 ≤ (k j : ℝ)^8 := by positivity
  exact sum_pos' (fun j _ => e j) ⟨i,mem_univ _,by positivity⟩

/-- True parametric derivative of the nonlinear chart, including the mean. -/
theorem mode_rate (k : Frequency) (θ : ℝ) (w x : Point) :
    HasDerivAt (fun t : ℝ => coordinate (t • mode k θ w) x)
      (multiplier k • vector (mode k θ w) x) 0 := by
  have h := coordinate_rate (mode k θ w) x
  rw [axes_mode] at h
  by_cases hk : k = 0
  · subst k
    rw [multiplier,if_pos rfl,one_smul]
    rw [mean_zero_mode θ w x] at h
    simpa [symbol] using h
  rw [multiplier,if_neg hk]
  rw [mean_mode hk,zero_add] at h
  exact h

#print axioms cosine_eight
#print axioms mode_axis
#print axioms multiplier_pos
#print axioms mode_rate
end Three
end ADM.DiffJet
