import TensorCubicEdgeIterates

/-! # Uniform bounds for the full radial polynomial including unequal triangles -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Edge
open Scan
variable {r : ℝ}

structure Unit (T : Triple) : Prop where
  x : 1 ≤ T.x
  y : 1 ≤ T.y
  z : 1 ≤ T.z

theorem discrete (g : Triad) : Unit (frequencies g) :=
  ⟨TensorForm.K_ge_one _,TensorForm.K_ge_one _,TensorForm.K_ge_one _⟩

variable {T : Triple}

theorem Unit.sum (h : Unit T) : 1 ≤ T.sum := by
  unfold Triple.sum
  linarith [h.x,h.y,h.z]

theorem Unit.prod (h : Unit T) : 1 ≤ T.prod :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h.x h.y) h.z

theorem Unit.pairs (h : Unit T) : T.pairs ≤ 3 * T.prod := by
  have hxy := mul_le_mul_of_nonneg_left h.z (mul_pos T.hx T.hy).le
  have hyz := mul_le_mul_of_nonneg_left h.x (mul_pos T.hy T.hz).le
  have hzx := mul_le_mul_of_nonneg_left h.y (mul_pos T.hz T.hx).le
  unfold Triple.pairs Triple.prod
  linarith only [hxy,hyz,hzx]

theorem Unit.sum_prod (h : Unit T) : T.sum ≤ 3 * T.prod := by
  refine le_trans ?_ h.pairs
  unfold Triple.sum Triple.pairs
  exact add_le_add (add_le_add (le_mul_of_one_le_right T.hx.le h.y)
    (le_mul_of_one_le_right T.hy.le h.z)) (le_mul_of_one_le_right T.hz.le h.x)

theorem weighted_norm (T : Triple) (b : ℕ → ℂ) :
    ‖weighted T b‖ ≤ ‖b 0‖ + T.sum * ‖b 1‖ + T.pairs * ‖b 2‖ + T.prod * ‖b 3‖ := by
  have hp : 0 < T.pairs := add_pos (add_pos (mul_pos T.hx T.hy) (mul_pos T.hy T.hz))
    (mul_pos T.hz T.hx)
  unfold weighted
  apply le_trans ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos T.positive,abs_of_pos hp,
    abs_of_pos T.prod_pos,le_refl]

theorem rest_decay (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s t : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, Unit T → ‖rest s t c f n T * T.sum‖ ≤ C * T.prod := by
  obtain ⟨a,ha,p⟩ := once (channel_smooth hf hc n 0) s t c
  obtain ⟨b,hb,q⟩ := once (channel_smooth hf hc n 1) s t c
  obtain ⟨d,hd,v⟩ := once (channel_smooth hf hc n 2) s t c
  obtain ⟨e,he,w⟩ := once (channel_smooth hf hc n 3) s t c
  refine ⟨a+3*b+3*d+e,by positivity,fun T hu => ?_⟩
  let z := fun j => test s t c T.sum (channel c f n j) * T.sum
  have h : rest s t c f n T * T.sum = weighted T z := by simp only [rest,weighted,z]; ring
  have hp : 0 < T.pairs := add_pos (add_pos (mul_pos T.hx T.hy) (mul_pos T.hy T.hz))
    (mul_pos T.hz T.hx)
  rw [h]
  apply (weighted_norm T z).trans
  calc
    _ ≤ a*T.prod + (3*T.prod)*b + (3*T.prod)*d + T.prod*e := by
      exact add_le_add (add_le_add (add_le_add ((p _).trans (le_mul_of_one_le_right ha hu.prod))
        (mul_le_mul hu.sum_prod (q _) (norm_nonneg _) (by have := T.prod_pos; positivity)))
        (mul_le_mul hu.pairs (v _) (norm_nonneg _) (by have := T.prod_pos; positivity)))
        (mul_le_mul_of_nonneg_left (w _) T.prod_pos.le)
    _ = _ := by ring

#print axioms weighted_norm
#print axioms rest_decay

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
