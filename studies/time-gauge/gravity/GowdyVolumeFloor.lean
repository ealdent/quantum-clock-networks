import GowdyVolumeFloorLimit
import GowdyVolumeFloorLower

/-! # Compactness of maximal subtraction on refined physical rotors

Both the normalized action and its rate converge locally uniformly
along the same subsequence. The normalization is the square of the
number of sites. The theorem uses no uniqueness hypothesis. -/

noncomputable section
namespace ADM.Gowdy.VolumeFloor
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]

theorem extract_rotor (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) :
    ∃ (φ : ℕ → ℕ) (f g : ℝ → ℝ), StrictMono φ ∧
      Limit hbar
        (fun n => scaled (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
        (fun n => rate (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) f g := by
  let G := fun i => rate (N i) (m i) (δ i) (η i) hbar
  have hG : ∀ i, Controlled hbar (G i) :=
    fun i => rate_control (N i) (m i) hbar (hδ i) (hη i)
  obtain ⟨φ,g,hφ,hg,ht,hu⟩ := compact_rate hG
  have hpos := limit_pos hr (η := η) hφ ht
  have hv := primitive_uniform (fun i => (hG (φ i)).continuous) hg.continuous hu
  have he : (fun n => primitive (G (φ n))) =
      (fun n => scaled (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) := by
    funext n t
    exact (scaled_eq _ _ _ _ _ t).symm
  change TendstoLocallyUniformly (fun n => primitive (G (φ n))) (primitive g) atTop at hv
  rw [he] at hv
  exact ⟨φ,primitive g,g,hφ,fun t =>
    hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t),hv,ht,hu,hg,hpos,rfl⟩

theorem scaled_diff (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar a b : ℝ) :
    scaled N m δ η hbar b - scaled N m δ η hbar a =
      (rotorCut N m δ η hbar).action a b / (N:ℝ)^2 := by
  let d := rotorCut N m δ η hbar
  rw [scaled,scaled,← sub_div,Cut.action,Cut.action,Cut.action,
    intervalIntegral.integral_interval_sub_left
      (d.cont.intervalIntegrable 0 b) (d.cont.intervalIntegrable 0 a)]

theorem action_tendsto {G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (h : Limit hbar (fun i => scaled (N i) (m i) (δ i) (η i) hbar) G f g) (a b : ℝ) :
    Tendsto (fun i => (rotorCut (N i) (m i) (δ i) (η i) hbar).action a b / (N i:ℝ)^2)
      atTop (𝓝 (f b - f a)) := by
  simp_rw [← scaled_diff]
  exact (h.pointwise b).sub (h.pointwise a)

omit [∀ n, NeZero (N n)] [∀ n, NeZero (m n)] in
theorem refines_comp (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Refines atTop (N ∘ φ) (m ∘ φ) (δ ∘ φ) (fun _ => hbar) (fun _ => 0) := by
  obtain ⟨w,hw,h₁⟩ := hr.span
  obtain ⟨u,hu,h₂⟩ := hr.quantum
  have hx := hφ.tendsto_atTop
  exact ⟨hr.sites.comp hx,hr.mesh.comp hx,⟨w,hw,hx.eventually h₁⟩,
    ⟨u,hu,hx.eventually h₂⟩,0,Eventually.of_forall fun _ => le_rfl⟩

private theorem locally_along {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : TendstoLocallyUniformly F f atTop) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoLocallyUniformly (F ∘ φ) f atTop := by
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x => ?_
  obtain ⟨S,hS,he⟩ := Metric.tendstoLocallyUniformly_iff.mp h ε hε x
  exact ⟨S,hS,hφ.tendsto_atTop.eventually he⟩

theorem Limit.along {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (h : Limit hbar F G f g) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Limit hbar (F ∘ φ) (G ∘ φ) f g :=
  ⟨fun t => (h.pointwise t).comp hφ.tendsto_atTop,locally_along h.uniform hφ,
    fun t => (h.rate_pointwise t).comp hφ.tendsto_atTop,locally_along h.rate_uniform hφ,
    h.regular,h.pos,h.formula⟩

#print axioms extract_rotor
#print axioms scaled_diff
#print axioms action_tendsto
#print axioms refines_comp
#print axioms Limit.along

end ADM.Gowdy.VolumeFloor
