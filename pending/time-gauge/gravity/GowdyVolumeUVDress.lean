import GowdyVolumeUVDressBase

/-! # Infinite normal-ordered shear on the radiation space

The exact inverse-mode factor in the shear gives a locally uniform
summable majorant on all signed scales, including scale zero.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

theorem atSite_overlap_bound (k b : ℝ) (n : ℕ) :
    ‖⟪ground.val,atSite k b n ground.val⟫_ℂ - 1‖ ≤
      (k * Real.exp (-b) / (8*Real.pi))^2 / 4 * (1/((n:ℝ)+1)^2) := by
  refine (centered_overlap_bound (shearRate (omega k n) b)).trans_eq ?_
  rw [shearRate_omega,div_mul_eq_div_div,mul_pow,div_pow]
  ring

theorem atSite_admissible (k b : ℝ) : Admissible ground (atSite k b) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (atSite_overlap_bound k b)
    (summable_sq.mul_left ((k * Real.exp (-b) / (8*Real.pi))^2 / 4))

/-- The unitary shear with the vacuum phase removed separately at every mode. -/
def chart (k b : ℝ) : Op Radiation :=
  implement ground (atSite k b) (atSite_admissible k b)

theorem chart_implements (k b : ℝ) : Product.Implements ground (atSite k b) (chart k b) :=
  VolumeUVProduct.implement_implements ground _ (atSite_admissible k b)

theorem chart_tendsto (k b : ℝ) (x : Radiation) :
    Tendsto (fun J => cutoff ground (atSite k b) J x) atTop (𝓝 (chart k b x)) :=
  implement_tendsto ground _ (atSite_admissible k b) x

theorem chart_move (k b : ℝ) {x : ℕ → Radiation} {y : Radiation}
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun J => cutoff ground (atSite k b) J (x J)) atTop (𝓝 (chart k b y)) :=
  VolumeUVProduct.implement_move ground _ (atSite_admissible k b) hx

theorem chart_add (k l b : ℝ) (x : Radiation) :
    chart k b (chart l b x) = chart (k+l) b x :=
  VolumeUVProduct.implement_comp ground _ _ _ (atSite_admissible l b) (atSite_admissible k b)
    (atSite_admissible (k+l) b) (atSite_add k l b) x

theorem chart_zero (b : ℝ) (x : Radiation) : chart 0 b x = x :=
  VolumeUVProduct.implement_id ground _ (atSite_admissible 0 b) (atSite_zero b) x

theorem chart_symm (k b : ℝ) : (chart k b).symm = chart (-k) b := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (chart k b).injective
  rw [LinearIsometryEquiv.apply_symm_apply,chart_add,add_neg_cancel,chart_zero]

private theorem local_bound (p : ℝ × ℝ) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ᶠ q in 𝓝 p, ∀ n,
      ‖⟪ground.val,atSite q.1 q.2 n ground.val⟫_ℂ - 1‖ ≤ d n := by
  let F (q : ℝ × ℝ) := (q.1 * Real.exp (-q.2) / (8*Real.pi))^2 / 4
  refine ⟨_,summable_sq.mul_left (F p + 1),?_⟩
  have hc : ContinuousAt F p := by unfold F; fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (show F p < F p + 1 by linarith))] with q hq
  change F q < F p + 1 at hq
  intro n
  exact (atSite_overlap_bound _ _ _).trans
    (mul_le_mul_of_nonneg_right hq.le (by positivity : (0:ℝ) ≤ 1/((n:ℝ)+1)^2))

theorem chart_joint (x : Radiation) :
    Continuous (fun p : ℝ × ℝ => chart p.1 p.2 x) :=
  VolumeUVProduct.implement_continuous ground (fun p : ℝ × ℝ => atSite p.1 p.2)
    (fun _ => atSite_admissible _ _) atSite_joint local_bound x

theorem chart_apply_joint :
    Continuous (fun p : (ℝ × ℝ) × Radiation => chart p.1.1 p.1.2 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨d,hd,h⟩ := local_bound p.1
  apply VolumeUVProduct.implement_continuousAt_apply ground
    (fun q : (ℝ × ℝ) × Radiation => atSite q.1.1 q.1.2) (fun _ => atSite_admissible _ _) p
    (fun n x => ((atSite_joint n x).comp continuous_fst).continuousAt)
    hd (continuousAt_fst.eventually h) (x := Prod.snd) continuousAt_snd

#print axioms atSite_overlap_bound
#print axioms atSite_admissible
#print axioms chart
#print axioms chart_implements
#print axioms chart_tendsto
#print axioms chart_move
#print axioms chart_add
#print axioms chart_zero
#print axioms chart_symm
#print axioms chart_joint
#print axioms chart_apply_joint

end ADM.Gowdy.VolumeUV
