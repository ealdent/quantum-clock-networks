import GowdyVolumeStrongMoving

/-! # A variance criterion covering fixed fields and joint refinement -/
noncomputable section
namespace ADM.Gowdy.VolumeStrong
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumePhase VolumeChannel
open Weyl (phase)
open scoped InnerProductSpace
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
variable {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s : ℕ → ℝ} {d : ℝ → ℝ} {I : Set ℝ}

def Budget (N : ℕ → ℕ) (b : ℕ → ℝ → ℝ) : Prop :=
  ∀ h : ℝ, ∃ H : ℕ → ℝ, (∀ᶠ n in atTop, h ≤ H n) ∧
    Tendsto (fun n => b n (H n) ^ 2 / N n) atTop (𝓝 (0:ℝ))

theorem Budget.fixed {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (b : ℝ → ℝ) :
    Budget N (fun _ => b) := fun h =>
  ⟨fun _ => h,Eventually.of_forall (fun _ => le_rfl),VolumeAdditive.vanish hN (b h ^ 2)⟩

theorem Budget.growing {N : ℕ → ℕ} {b : ℕ → ℝ → ℝ} {H : ℕ → ℝ}
    (hh : Tendsto H atTop atTop)
    (he : Tendsto (fun n => b n (H n) ^ 2 / N n) atTop (𝓝 (0:ℝ))) :
    Budget N b := fun h => ⟨H,hh.eventually (eventually_ge_atTop h),he⟩

theorem Budget.concentrates {N : ℕ → ℕ} {b : ℕ → ℝ → ℝ} (he : Budget N b)
    (hb : ∀ n t h, |t| ≤ h → residual (A n) (v n) (N n) t ≤
      Real.sqrt (b n h ^ 2 / N n)) : Concentrates A v (fun n => (N n : ℝ)) := by
  intro h
  obtain ⟨H,hH,hb'⟩ := he h
  have ha := hb'.sqrt
  rw [Real.sqrt_zero] at ha
  refine ⟨_,ha,?_⟩
  filter_upwards [hH] with n hn
  exact ⟨Real.sqrt_nonneg _,fun r hr => hb n r _ (hr.trans hn)⟩

open VolumeRotor VolumeTrial VolumeSize
variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]
local notation "D" => fun n => VolumeGraph.fixed (lattice (N n) (m n) (δ n) (η n) hbar)
local notation "V₀" => fun n => state (N n) (m n) (δ n) (η n) hbar
local notation "S₀" => fun n => (N n:ℝ)
local notation "A₀" => fun n => regulator (N n) (m n) (δ n) (η n) hbar
local notation "B₀" => fun n => VolumeMoving.physical (lattice (N n) (m n) (δ n) (η n) hbar)

theorem original_concentrates
    (hb : Budget N (fun n => VolumeConcentration.envelope (m n) (δ n) (η n) hbar)) :
    @Concentrates D (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      A₀ V₀ S₀ :=
  hb.concentrates fun n _ _ ht =>
    VolumeConcentration.residual_le (N := N n) (m := m n) (δ n) (η n) hbar ht

theorem moving_concentrates (hb : Budget N (fun n => envelope (m n) (δ n) (η n) hbar)) :
    @Concentrates D (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      B₀ V₀ S₀ :=
  hb.concentrates fun n _ _ ht => moving_residual (N := N n) (m := m n) (δ n) (η n) hbar ht

#print axioms Budget
#print axioms Budget.fixed
#print axioms Budget.growing
#print axioms Budget.concentrates
#print axioms original_concentrates
#print axioms moving_concentrates

end ADM.Gowdy.VolumeStrong
