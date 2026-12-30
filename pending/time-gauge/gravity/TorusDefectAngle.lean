import TorusDefectSpin

/-! # A uniform rotation estimate on the clipped disk -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

private theorem lipschitz {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hb : ∀ x, |g x| ≤ 1) (v : ℝ) : |f v - f 0| ≤ |v| := by
  have hv := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=f) (C:=1) (fun x _ => (h x).differentiableAt)
    (fun x _ => by rw [(h x).deriv,Real.norm_eq_abs]; exact hb x) (mem_univ 0) (mem_univ v)
  simpa only [sub_zero,Real.norm_eq_abs,one_mul] using hv

theorem change_spin (v : ℝ) (x : Plane) (hb : ∀ n, |x n| ≤ a) (k : Fin 2) :
    |spin v x k - x k| ≤ 2*a*|v| := by
  have hc : |Real.cos v - 1| ≤ |v| := by
    simpa using lipschitz Real.hasDerivAt_cos
      (fun x => by rw [abs_neg]; exact Real.abs_sin_le_one x) v
  have hs : |Real.sin v| ≤ |v| := by
    simpa using lipschitz Real.hasDerivAt_sin Real.abs_cos_le_one v
  have h1 (m : Fin 2) : |(Real.cos v-1)*x m| ≤ a * |v| := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul (hb m) hc (abs_nonneg _) ((abs_nonneg _).trans (hb m))
  have h2 (m : Fin 2) : |Real.sin v*x m| ≤ a * |v| := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul (hb m) hs (abs_nonneg _) ((abs_nonneg _).trans (hb m))
  rw [mul_assoc,two_mul]
  fin_cases k
  · change |Real.cos v * x 0 - Real.sin v * x 1 - x 0| ≤ _
    rw [show Real.cos v * x 0 - Real.sin v*x 1 - x 0 =
      (Real.cos v-1)*x 0 + -(Real.sin v*x 1) by ring]
    exact (abs_add_le _ _).trans (add_le_add (h1 0) (by rw [abs_neg]; exact h2 1))
  change |Real.sin v * x 0 + Real.cos v * x 1 - x 1| ≤ _
  rw [show Real.sin v*x 0 + Real.cos v*x 1 - x 1 =
    Real.sin v*x 0 + (Real.cos v-1)*x 1 by ring]
  exact (abs_add_le _ _).trans (add_le_add (h2 0) (h1 1))

#print axioms change_spin

end ADM.Quantum.TorusAtlas.Clip.Defect
