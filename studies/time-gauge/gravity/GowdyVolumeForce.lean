import GowdyVolumeForceUniform
import GowdyVolumeConvexBounds

/-! # The positive speed increment survives refinement

An upper bound on the speed at the right endpoint controls the kinetic
term at every earlier point. The resulting uniform positive lower bound
on the derivative gives a lower bound on all secants of an interval.
Only the secant inequality is passed to a pointwise finite limit.
-/
noncomputable section
namespace ADM.Gowdy.VolumeForce
open VolumeRotor (lattice Space)
open VolumeGraph (fixed meshGap Refines)
open VolumeMoving (T V physicalT physicalV)
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3300

variable {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {δ hbar b : ι → ℝ}
variable [∀ i, NeZero (N i)] [∀ i, NeZero (m i)] (η : ι → ℝ)
local notation "A" => fun i => lattice (N i) (m i) (δ i) (η i) (hbar i)
open Set
open VolumeProp (U)
open VolumePhase (μ)
open VolumeMoving (physical physicalSplit)
variable (v : ∀ i : ι, fixed (lattice (N i) (m i) (δ i) (η i) (hbar i)))


theorem derivative_lower (h : Refines l N m δ hbar b)
    (hv : ∀ᶠ i in l, ‖v i‖ = 1) {D : ℝ} (hD : 0 < D) (s t : ℝ)
    (ht : ∀ᶠ i in l, μ (physical (A i)) (v i) (N i:ℝ) t ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ r ∈ Icc s t, c ≤ deriv (μ (physical (A i)) (v i) (N i:ℝ)) r := by
  obtain ⟨c,hc,he⟩ := acceleration η h hD s
  refine ⟨c,hc,?_⟩
  filter_upwards [he,hv,ht] with i hi hin hit r hr
  let y := U (physical (A i)) (N i:ℝ) 0 r (v i)
  have hy : ‖y‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans hin
  have hp : 0 < (N i:ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos _))
  have hm := (physicalSplit (A i)).μ_monotone (v i) (N i:ℝ) hr.2
  have hT := ((physicalSplit (A i)).kinetic_le r y).trans
    ((div_le_iff₀ hp).mp (hm.trans hit))
  rw [((physicalSplit (A i)).μ_derivative (v i) (N i:ℝ) r).deriv,
    ← (physicalSplit (A i)).numerator_mean]
  exact (le_div_iff₀ hp).mpr (hi r hr.1 y hy hT)

theorem secant_lower (h : Refines l N m δ hbar b)
    (hv : ∀ᶠ i in l, ‖v i‖ = 1) {D : ℝ} (hD : 0 < D) (s t : ℝ)
    (ht : ∀ᶠ i in l, μ (physical (A i)) (v i) (N i:ℝ) t ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y →
      c * (y-x) ≤ μ (physical (A i)) (v i) (N i:ℝ) y - μ (physical (A i)) (v i) (N i:ℝ) x := by
  obtain ⟨c,hc,he⟩ := derivative_lower η v h hv hD s t ht
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with i hi
  have hd : Differentiable ℝ (μ (physical (A i)) (v i) (N i:ℝ)) := fun r =>
    ((physicalSplit (A i)).μ_derivative (v i) (N i:ℝ) r).differentiableAt
  exact (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv hd.continuous.continuousOn
    hd.differentiableOn (fun r hr => hi r (interior_subset hr))

variable [l.NeBot] {f : ℝ → ℝ}

theorem limit_slope (h : Refines l N m δ hbar b)
    (hv : ∀ᶠ i in l, ‖v i‖ = 1)
    (hf : ∀ r : ℝ, Tendsto (fun i => μ (physical (A i)) (v i) (N i:ℝ) r) l (𝓝 (f r))) (s t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, x ≤ y →
      c * (y-x) ≤ f y - f x := by
  have ht : f t < |f t| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
  obtain ⟨c,hc,he⟩ := secant_lower η v h hv (by positivity : 0 < |f t| + 1)
    s t ((hf t).eventually_le_const ht)
  refine ⟨c,hc,?_⟩
  intro x hx y hy hxy
  exact ge_of_tendsto ((hf y).sub (hf x)) (he.mono fun _ hi => hi x hx y hy hxy)

theorem limit_strict (h : Refines l N m δ hbar b)
    (hv : ∀ᶠ i in l, ‖v i‖ = 1)
    (hf : ∀ r : ℝ, Tendsto (fun i => μ (physical (A i)) (v i) (N i:ℝ) r) l (𝓝 (f r))) : StrictMono f := by
  intro s t hst
  obtain ⟨c,hc,he⟩ := limit_slope η v h hv hf s t
  have hi := he s (left_mem_Icc.mpr hst.le) t (right_mem_Icc.mpr hst.le) hst.le
  exact sub_pos.mp ((mul_pos hc (sub_pos.mpr hst)).trans_le hi)


#print axioms derivative_lower
#print axioms secant_lower
#print axioms limit_slope
#print axioms limit_strict
end ADM.Gowdy.VolumeForce
