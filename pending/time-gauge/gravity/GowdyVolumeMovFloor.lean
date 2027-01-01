import GowdyVolumeMovFloorLimit
import GowdyVolumeFloor

/-! # Common compactness of moving-frame ground rates and subtractions

The right endpoint alone controls the ground rate to its left.
The gradient lower bound therefore survives any finite pointwise
limit under refinement. No choice of minimizing vectors along a
continuous path is needed. -/
noncomputable section
namespace ADM.Gowdy.VolumeMovFloor
open Filter Set
open VolumeGraph (Refines fixed)
open VolumeMoving (physical physicalT physicalV physicalSplit)
open VolumeRotor (lattice)
open VolumeProp (Model)
open VolumeConvex (Split)
open VolumeSubtract (Cut optimal ground ground_lower ground_nonneg ground_vector physical_nontrivial)
open VolumeAccel (mean mean_add mean_scale)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

open VolumeFloor (primitive)
variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]
local notation "rates" => fun i => rate (N i) (m i) (δ i) (η i) hbar

theorem eventually_slope (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    {D t : ℝ} (hD : 0 < D) (ht : ∀ᶠ i in atTop, rates i t ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ a b : ℝ, a ≤ b → b ≤ t →
      c * (Real.exp (2*b) - Real.exp (2*a)) ≤ rates i b - rates i a := by
  obtain ⟨c,hc,he⟩ := VolumeForce.lower η hr hD
  refine ⟨c,hc,?_⟩
  filter_upwards [ht,he] with i hi hf a b hab hbt
  exact rate_slope (N i) (m i) (δ i) (η i) hbar hab
    ((rate_mono _ _ _ _ _ hbt).trans hi) hf

theorem limit_slope (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    {g : ℝ → ℝ} (hg : ∀ t, Tendsto (fun i => rates i t) atTop (𝓝 (g t))) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ, a ≤ b → b ≤ t →
      c * (Real.exp (2*b) - Real.exp (2*a)) ≤ g b - g a := by
  have ht : g t < |g t| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
  obtain ⟨c,hc,he⟩ := eventually_slope (η:=η) hr
    (by positivity : 0 < |g t| + 1) ((hg t).eventually_le_const ht)
  exact ⟨c,hc,fun a b hab hbt =>
    ge_of_tendsto ((hg b).sub (hg a)) (he.mono fun _ hi => hi a b hab hbt)⟩

theorem limit_concave {g : ℝ → ℝ} (hg : ∀ t, Tendsto (fun i => rates i t) atTop (𝓝 (g t))) :
    ConcaveOn ℝ (Ioi (0:ℝ)) (fun r => g (Real.log r/2)) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  exact le_of_tendsto_of_tendsto
    (((hg (Real.log x/2)).const_smul a).add ((hg (Real.log y/2)).const_smul b))
    (hg (Real.log (a • x + b • y)/2))
    (Eventually.of_forall fun i =>
      (rate_concave (N i) (m i) (δ i) (η i) hbar).2 hx hy ha hb hab)

theorem of_speed (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    {g : ℝ → ℝ} (h : VolumeSmooth.Limit (VolumeTrial.cost hbar 0) rates g) :
    Limit hbar rates g :=
  ⟨h,limit_slope hr h.pointwise,limit_concave h.pointwise⟩

theorem of_subspeed (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : ℝ → ℝ}
    (h : VolumeSmooth.Limit (VolumeTrial.cost hbar 0) (rates ∘ φ) g) :
    Limit hbar (rates ∘ φ) g := by
  letI : ∀ i, NeZero ((N ∘ φ) i) := fun i => inferInstanceAs (NeZero (N (φ i)))
  letI : ∀ i, NeZero ((m ∘ φ) i) := fun i => inferInstanceAs (NeZero (m (φ i)))
  exact of_speed (η := η ∘ φ) (VolumeFloor.refines_comp hr hφ) h

theorem extract_eventually (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hη : ∀ᶠ i in atTop, 0 < η i) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Limit hbar (rates ∘ φ) g := by
  obtain ⟨w,hw,hspan⟩ := hr.span
  have he : ∀ᶠ i in atTop, VolumeSmooth.Controlled (VolumeTrial.cost hbar 0) (rates i) := by
    filter_upwards [hspan,hη] with i hi hi'
    exact rate_control _ _ _ _ _ (pos_of_mul_pos_right (hw.trans_le hi) (Nat.cast_nonneg _)) hi'
  obtain ⟨φ,g,hφ,hg⟩ := VolumeSmooth.compact_eventually (G := rates) he
  exact ⟨φ,g,hφ,of_subspeed (η := η) hr hφ hg⟩

theorem extract_rotor (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧
      Limit hbar (fun i => rate (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar) g := by
  obtain ⟨φ,g,hφ,hg⟩ := VolumeSmooth.compact_speed (G := rates)
    (fun i => rate_control (N i) (m i) (δ i) (η i) hbar (hδ i) (hη i))
  exact ⟨φ,g,hφ,of_subspeed (η := η) hr hφ hg⟩

theorem Limit.actions {g : ℝ → ℝ} (h : Limit hbar rates g) :
    TendstoLocallyUniformly (fun i => scaled (N i) (m i) (δ i) (η i) hbar)
      (primitive g) atTop := by
  simp_rw [scaled_eq]
  exact h.speed.action_uniform

theorem Limit.action_tendsto {g : ℝ → ℝ} (h : Limit hbar rates g) (a b : ℝ) :
    Tendsto (fun i => (rotorCut (N i) (m i) (δ i) (η i) hbar).action a b / (N i:ℝ)^2)
      atTop (𝓝 (primitive g b - primitive g a)) := by
  simp_rw [← scaled_diff,scaled_eq]
  exact (h.speed.action_pointwise b).sub (h.speed.action_pointwise a)

#print axioms eventually_slope
#print axioms limit_slope
#print axioms limit_concave
#print axioms of_speed
#print axioms of_subspeed
#print axioms extract_eventually
#print axioms extract_rotor
#print axioms Limit.actions
#print axioms Limit.action_tendsto
end ADM.Gowdy.VolumeMovFloor
