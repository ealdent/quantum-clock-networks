import GowdyVolumeLimitRotor

/-! # Existence of nondegenerate subsequential clock laws at the sharp scale -/
noncomputable section
namespace ADM.Gowdy.VolumeLimit
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeSharp VolumePack VolumeFlow
open ArealFourier (fourier)
open scoped ENNReal
variable {D a b c d h ε : ℝ} {f g : Plane → ℝ} {F : ℕ → Plane → ℝ}

open VolumeGraph VolumeRotor VolumeTrial VolumeEscape History
variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]

/-- Joint scalar limit of the two conditional laws. Either axis can range
over the full real line while the other stays in a fixed compact interval. -/
structure Limit (D : ℝ) (F : ℕ → Plane → ℝ) (g : Plane → ℝ) : Prop where
  controls : Profile D g
  speed : Faster g
  pointwise : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (g p))
  uniform : ∀ h : ℝ, 0 ≤ h →
    TendstoUniformlyOn F g atTop {p : Plane | |p.1| ≤ h ∨ |p.2| ≤ h}

theorem extract_rotor (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) :
    ∃ (φ : ℕ → ℕ) (g : Plane → ℝ), StrictMono φ ∧
      Limit (cost hbar 0)
        (fun n => reading (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) g := by
  let R := fun n => reading (N n) (m n) (δ n) (η n) hbar
  have hc : ∀ n, Profile (cost hbar 0) (R n) :=
    fun n => critical (N n) (m n) hbar (hδ n) (hη n)
  obtain ⟨φ,g,hφ,hg,hp,hu⟩ := joint hc
  have hs := survives (η := η) (f := g) (refine_subsequence hr hφ)
    (fun p => tendsto_map'_iff.mpr (hp p))
  exact ⟨φ,g,hφ,hg,hs,hp,fun _ hh =>
    strips (F := R ∘ φ) (cost_pos _ _).le (fun n => hc (φ n)) hg hu hh⟩
/-- Both local fields get a vanishing mesh and a diverging coordinate range. -/
theorem example_grid {hbar : ℝ} (hp : hbar ≠ 0) :
    ∃ (φ : ℕ → ℕ) (g : Plane → ℝ), StrictMono φ ∧
      Limit (cost hbar 0) (fun n => reading (φ n + 2) ((φ n + 2)^2)
        ((φ n:ℝ)+2)⁻¹ ((φ n:ℝ)+2)⁻¹ hbar) g := by
  have ht : Tendsto (fun n : ℕ => n+2) atTop atTop :=
    tendsto_add_atTop_nat 2
  have hs : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hw : Tendsto (fun n : ℕ => (↑((n+2)^2 : ℕ) : ℝ)*((n:ℝ)+2)⁻¹) atTop atTop := by
    refine hs.congr ?_
    intro n
    push_cast
    field_simp
  exact extract_rotor (N := fun n => n+2) (m := fun n => (n+2)^2)
    (δ := fun n => ((n:ℝ)+2)⁻¹) (η := fun n => ((n:ℝ)+2)⁻¹)
    (Refines.standard ht hs.inv_tendsto_atTop hw hp 0)
    (fun _ => by positivity) (fun _ => by positivity)

#print axioms Limit
#print axioms extract_rotor
#print axioms example_grid

end ADM.Gowdy.VolumeLimit
