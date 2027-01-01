import GowdyVolumeComparedStrips

/-! # Common subsequence for the bare and maximally subtracted clocks -/

noncomputable section
namespace ADM.Gowdy.VolumeCompared
open VolumeSharp VolumePack VolumeFlow VolumeEscape History
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

/-- The kernel, readings, maximal action and its derivative all use the
same subsequence of the original physical rotors. -/
structure Joint (N m : ℕ → ℕ) [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]
    (δ η : ℕ → ℝ) (hbar : ℝ) (φ : ℕ → ℕ)
    (F : Plane → ℝ) (K : VolumeKernel.Kernel) (f g : ℝ → ℝ) : Prop where
  observed : VolumeKernel.Observed (cost hbar 0)
    (fun n => reading (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
    (fun n => VolumeKernel.sample (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) F K
  floor : VolumeFloor.Limit hbar
    (fun n => VolumeFloor.scaled (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
    (fun n => VolumeFloor.rate (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) f g
  controls : Profile (cost hbar 0) (translated F f)
  pointwise : ∀ p, Tendsto
    (fun n => subtracted (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar p)
    atTop (𝓝 (translated F f p))
  uniform : ∀ h : ℝ, 0 ≤ h → TendstoUniformlyOn
    (fun n => subtracted (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
    (translated F f) atTop {p : Plane | |p.1| ≤ h ∨ |p.2| ≤ h}

variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]
  {φ : ℕ → ℕ} {F : Plane → ℝ} {K : VolumeKernel.Kernel} {f g : ℝ → ℝ}

theorem of_limits (hs : Tendsto (fun n => N (φ n)) atTop atTop)
    (ho : VolumeKernel.Observed (cost hbar 0)
      (fun n => reading (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
      (fun n => VolumeKernel.sample (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) F K)
    (hf : VolumeFloor.Limit hbar
      (fun n => VolumeFloor.scaled (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
      (fun n => VolumeFloor.rate (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) f g) :
    Joint N m δ η hbar φ F K f g := by
  let Y := fun n => subtracted (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar
  have hu (h : ℝ) (hh : 0 ≤ h) :
      TendstoUniformlyOn Y (translated F f) atTop {p : Plane | |p.1| ≤ h} :=
    bounded_area (tendsto_natCast_atTop_atTop.comp hs) ho.law hf.continuous hf.uniform
      (fun n => approx (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) hh
  have hp (p : Plane) : Tendsto (fun n => Y n p) atTop (𝓝 (translated F f p)) :=
    (hu |p.1| (abs_nonneg _)).tendsto_at (show |p.1| ≤ |p.1| from le_rfl)
  have hc : Profile (cost hbar 0) (translated F f) := by
    apply translated_profile (cost_pos _ _).le ho.law.controls hf.strict.monotone hf.zero
    intro a b c d hab hd
    exact le_of_tendsto_of_tendsto (hp (b,d)) (hp (a,c)) (Eventually.of_forall fun n =>
      cone (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar hab hd)
  refine ⟨ho,hf,hc,hp,fun h hh => both_strips (Y := Y) hc (fun n =>
    prob (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) ?_ hu hh⟩
  exact fun n _ _ _ hab =>
    cone (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar hab (by linarith)

theorem extract_rotor (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) :
    ∃ (φ : ℕ → ℕ) (F : Plane → ℝ) (K : VolumeKernel.Kernel) (f g : ℝ → ℝ),
      StrictMono φ ∧ Joint N m δ η hbar φ F K f g := by
  obtain ⟨ψ,f,g,hψ,hf⟩ := VolumeFloor.extract_rotor hr hδ hη
  letI : ∀ n, NeZero ((N ∘ ψ) n) := fun n => inferInstanceAs (NeZero (N (ψ n)))
  letI : ∀ n, NeZero ((m ∘ ψ) n) := fun n => inferInstanceAs (NeZero (m (ψ n)))
  obtain ⟨θ,F,K,hθ,ho⟩ := VolumeKernel.quantum_limit (η := η ∘ ψ)
    (VolumeFloor.refines_comp hr hψ) (fun n => hδ (ψ n)) (fun n => hη (ψ n))
  exact ⟨ψ ∘ θ,F,K,f,g,hψ.comp hθ,
    of_limits (hr.sites.comp (hψ.comp hθ).tendsto_atTop) ho (hf.along hθ)⟩

#print axioms Joint
#print axioms of_limits
#print axioms extract_rotor

end ADM.Gowdy.VolumeCompared
