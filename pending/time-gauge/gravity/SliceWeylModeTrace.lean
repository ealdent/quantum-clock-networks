import SliceWeylModeBase

/-! # Exact four-dimensional trace subtraction -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

variable {g b : Two}

theorem Dual.dimension (h : Dual g b) : trace b g = 4 := by
  have he (i : Axis) : ∑ k, b i k * g i k = 1 := by
    simpa only [h.sym i,if_pos rfl] using h.cancel i i
  simp [trace,he]

theorem Dual.dot_symm (h : Dual g b) (u v : One) : dot4 b u v = dot4 b v u := by
  unfold dot4 trace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [h.inv,mul_comm (u i)]

theorem Dual.dot_row (h : Dual g b) (u : One) (i : Axis) : dot4 b u (g i) = u i := by
  unfold dot4 trace
  simp only [h.sym i,mul_left_comm _ (u _),← Finset.mul_sum,h.cancel]
  simp

theorem Dual.row_dot (h : Dual g b) (i : Axis) (u : One) : dot4 b (g i) u = u i :=
  (h.dot_symm _ _).trans (h.dot_row _ _)

theorem Dual.ricci_kul (h : Dual g b) (S : Two) :
    ricci b (kul g S) = (2:ℝ) • S + trace b S • g := by
  funext j l
  have he : (fun i k => kul g S i j k l) =
      S j l • g - (fun i k => g l i * S j k) - (fun i k => S i l * g j k) +
        g j l • S := by
    funext i k
    simp only [kul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [h.sym l i]; ring
  rw [ricci,he,trace_add,trace_sub,trace_sub,trace_scale,trace_scale,h.dimension]
  have h₁ : trace b (fun i k => g l i * S j k) = S j l := h.row_dot l (S j)
  have h₂ : trace b (fun i k => S i l * g j k) = S j l := h.dot_row (fun i => S i l) j
  rw [h₁,h₂]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Dual.weyl_kul (h : Dual g b) (S : Two) : weyl g b (kul g S) = 0 := by
  funext i j k l
  simp only [weyl,h.ricci_kul,trace_add,trace_scale,h.dimension,kul,
    Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  ring

theorem Dual.weyl_trace_free (h : Dual g b) (R : Four) :
    ricci b (weyl g b R) = 0 := by
  have he : weyl g b R = R + kul g
      (((-1/2:ℝ) • ricci b R) + (trace b (ricci b R)/12) • g) := by
    funext i j k l
    simp only [weyl,kul,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [he,ricci_add,h.ricci_kul,trace_add,trace_scale,trace_scale,h.dimension]
  funext i j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  ring

theorem weyl_scale (g b : Two) (R : Four) {s : ℝ} (hs : s ≠ 0) :
    weyl (s • g) (s⁻¹ • b) (s • R) = s • weyl g b R := by
  have hr : ricci (s⁻¹ • b) (s • R) = ricci b R := by
    rw [ricci_scale]
    funext i j
    simp only [ricci,trace_scale_left,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hs]
  funext i j k l
  simp only [weyl,hr,trace_scale_left,kul,Pi.smul_apply,smul_eq_mul]
  field_simp

#print axioms Dual.weyl_kul
#print axioms Dual.weyl_trace_free
#print axioms weyl_scale
end ADM.Slice.Tidal.Mode
