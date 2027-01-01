import GowdyVolumeKernelFinite

/-! # A common regulator sequence for the laws and the quantum kernels -/
noncomputable section
namespace ADM.Gowdy.VolumeKernel
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeProp VolumeGraph VolumeSharp VolumeGram
open scoped InnerProductSpace ComplexConjugate
variable {D h a b s p q : ℝ}

open VolumeRotor VolumeTrial VolumeLimit VolumeGramLaw
variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]

def sample (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) : Kernel :=
  kernel (lattice N m δ η hbar) (state N m δ η hbar) N

theorem sample_finite (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) :
    Finite (4 * cost hbar 0) (N : ℝ) (sample N m δ η hbar) :=
  finite (lattice N m δ η hbar) (state N m δ η hbar) (cost_pos hbar 0).le
    (Nat.cast_pos.mpr (NeZero.pos _)) (state_norm N m δ η hbar)
    (state_bound N m hbar 0 hδ hη)

structure Joint (D : ℝ) (F : ℕ → Plane → ℝ) (G : ℕ → Kernel) (f : Plane → ℝ)
    (g : Kernel) : Prop where
  law : Limit D F f
  overlap : Converges G g
  data : Admissible (4*D) g

theorem rotor (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) :
    ∃ (φ : ℕ → ℕ) (f : Plane → ℝ) (g : Kernel), StrictMono φ ∧
      Joint (cost hbar 0)
        (fun n => reading (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
        (fun n => sample (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) f g := by
  obtain ⟨ψ,f,hψ,hf⟩ := extract_rotor hr hδ hη
  have hs : Tendsto (fun n => (N (ψ n):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hr.sites.comp hψ.tendsto_atTop)
  obtain ⟨θ,g,hθ,hg,ha⟩ := VolumeKernel.extract hs (fun n =>
    sample_finite (N (ψ n)) (m (ψ n)) (δ (ψ n)) (η (ψ n)) hbar (hδ _) (hη _))
  exact ⟨ψ ∘ θ,f,g,hψ.comp hθ,sublimit hf hθ,hg,ha⟩

#print axioms sample
#print axioms sample_finite
#print axioms Joint
#print axioms rotor

end ADM.Gowdy.VolumeKernel
