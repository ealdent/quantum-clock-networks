import SliceWeylModeMetric

/-! # Ricci of the conformal metric in temporal gauge

An exact identity before differentiation in the TT wave amplitude. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open HJ.Flow

theorem ricci_rescale (b : Two) (R : Four) {s : ℝ} (hs : s ≠ 0) :
    ricci (s⁻¹ • b) (s • R) = ricci b R := by
  rw [ricci_scale]
  funext i j
  simp only [ricci,trace_scale_left,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hs]

variable {b g : Two}

private theorem Dual.log_pair (h : Dual g b) (hg : g none = flat none)
    (c t : ℝ) (v : One) : dot4 b v (logD c t) = -(hubble c * size c t) * v none := by
  have he : logD c t = (-(hubble c * size c t)) • g none := by
    rw [hg]
    funext i
    cases i <;> simp [flat,sign,logD]
  rw [he,← h.dot_row v none]
  simp only [dot4,trace,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem Dual.slice_correction (h : Dual g b) (hg : g none = flat none) (d : Three)
    (hd : ∀ a i, d a none i = 0) (c t : ℝ) :
    correction g b (logD c t) (logDD c t) d =
      ((hubble c * size c t)/2) • d none + ((hubble c * size c t)^2/2) • g := by
  funext i j
  have he : logDD c t i j = logD c t i * logD c t j := by
    cases i <;> cases j <;> simp [logDD,logD,sq]
  rw [correction,h.log_pair hg,h.log_pair hg,he]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,connection,hd,logD]
  ring

/-- In temporal gauge the full conformal correction to Ricci consists of
the background term, the Hubble damping term and the temporal trace term. -/
theorem Dual.slice_ricci (h : Dual g b) (hg : g none = flat none) (d : Three) (D : Four)
    (hs : ∀ a, Symmetric (d a)) (hd : ∀ a i, d a none i = 0) (c t : ℝ) :
    ricci ((size c t ^ 2)⁻¹ • b)
      (riemann ((size c t ^ 2)⁻¹ • b)
        (size c t ^ 2 • rescaledD g (logD c t) d)
        (size c t ^ 2 • rescaledDD g (logD c t) (logDD c t) d D)) =
      ricci b (riemann b d D) + (3 * (hubble c * size c t)^2) • g +
      (hubble c * size c t) • d none +
      (hubble c * size c t/2 * trace b (d none)) • g := by
  have ha := pow_ne_zero 2 (size_pos c t).ne'
  rw [riemann_scale _ _ _ ha,ricci_rescale _ _ ha,h.riemann_conformal _ _ _ _ hs,
    ricci_add,h.ricci_kul,h.slice_correction hg _ hd,trace_add,trace_scale,trace_scale,h.dimension]
  funext i j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

#print axioms Dual.slice_correction
#print axioms Dual.slice_ricci
end ADM.Slice.Tidal.Mode
