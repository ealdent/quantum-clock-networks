import GowdyVolumeLimitFaster
import GowdyVolumeSharp
import GowdyVolumeEscape

/-! # Radiation survives every convergent subsequence of critical rotor readings -/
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
local notation "E" => fun i => (fixed (lattice (N i) (m i) (δ i) (η i) hbar) : Type)
local notation "A" => fun i => regulator (N i) (m i) (δ i) (η i) hbar
local notation "s" => fun i => (N i : ℝ)
local notation "Xv" => fun i => input (N i) (m i) (δ i) (η i) hbar
local notation "Ag" => fun i => inferInstanceAs (NormedAddCommGroup (E i))
local notation "Ip" => fun i => inferInstanceAs (InnerProductSpace ℂ (E i))
local notation "Cp" => fun i => inferInstanceAs (CompleteSpace (E i))

theorem survives {u : Filter ℕ} [u.NeBot]
    (hr : Refines u N m δ (fun _ => hbar) (fun _ => 0))
    (ht : ∀ p : Plane, Tendsto (fun n => reading (N n) (m n) (δ n) (η n) hbar p)
      u (𝓝 (f p))) : Faster f :=
  @faster f ℕ E Ag Ip Cp u _ A Xv s (tendsto_natCast_atTop_atTop.comp hr.sites)
    (Eventually.of_forall (fun i => carrier (N i) (m i) (δ i) (η i) hbar))
    (Eventually.of_forall (fun i => normalized (N i) (m i) (δ i) (η i) hbar))
    (grows η hr) ht

omit [∀ n, NeZero (N n)] [∀ n, NeZero (m n)] in
theorem refine_subsequence (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Refines (Filter.map φ atTop) N m δ (fun _ => hbar) (fun _ => 0) := by
  have hm := hφ.tendsto_atTop
  obtain ⟨x,hx,h₁⟩ := hr.span
  obtain ⟨y,hy,h₂⟩ := hr.quantum
  exact ⟨hr.sites.mono_left hm,hr.mesh.mono_left hm,
    ⟨x,hx,h₁.filter_mono hm⟩,⟨y,hy,h₂.filter_mono hm⟩,0,Eventually.of_forall fun _ => le_rfl⟩

#print axioms survives
#print axioms refine_subsequence

end ADM.Gowdy.VolumeLimit
