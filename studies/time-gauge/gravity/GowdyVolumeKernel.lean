import GowdyVolumeKernelChange

/-! # An observable quantum kernel on every refining rotor sequence, after extraction -/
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

structure Observed (D : ℝ) (F : ℕ → Plane → ℝ) (G : ℕ → Kernel) (f : Plane → ℝ)
    (g : Kernel) : Prop extends Joint D F G f g where
  windows : Window f g
  densities : ∀ h : ℝ, TendstoUniformlyOn (fun n (x : Plane) => density (G n x.1) x.1 x.2)
      (fun x => density (g x.1) x.1 x.2) atTop {x | |x.1| ≤ h}
  moving : ∀ {a b : ℝ}, a < b → ∃ p ∈ Icc (0:ℝ) 1, ∃ q ∈ Icc (0:ℝ) 1,
    p ≠ q ∧ g b p q ≠ g a p q

theorem sample_regular (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar t : ℝ) :
    VolumeGramLaw.Regular (sample N m δ η hbar t) :=
  kernel_regular (lattice N m δ η hbar) (state N m δ η hbar)
    (Nat.cast_pos.mpr (NeZero.pos _)) t

theorem sample_window (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    Window (reading N m δ η hbar) (sample N m δ η hbar) :=
  fun t _ _ h => below_eq (lattice N m δ η hbar) (state N m δ η hbar)
    (Nat.cast_pos.mpr (NeZero.pos _)) t h

theorem Joint.observed {F : ℕ → Plane → ℝ} {G : ℕ → Kernel} {f : Plane → ℝ} {g : Kernel}
    (hj : Joint D F G f g) (hd : 0 ≤ D)
    (hr : ∀ n t, VolumeGramLaw.Regular (G n t)) (hw : ∀ n, Window (F n) (G n)) :
    Observed D F G f g := by
  have h := hj.window hr hw
  exact ⟨hj,h,hj.density_strip hr,fun hab =>
    changed hd hj.law.controls hj.law.speed h hj.data hab⟩

theorem quantum_limit (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (hδ : ∀ n, 0 < δ n) (hη : ∀ n, 0 < η n) :
    ∃ (φ : ℕ → ℕ) (f : Plane → ℝ) (g : Kernel), StrictMono φ ∧
      Observed (cost hbar 0)
        (fun n => reading (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
        (fun n => sample (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar) f g := by
  obtain ⟨φ,f,g,hφ,hj⟩ := rotor hr hδ hη
  exact ⟨φ,f,g,hφ,hj.observed (cost_pos hbar 0).le
    (fun _ => sample_regular _ _ _ _ _) (fun _ => sample_window _ _ _ _ _)⟩

#print axioms Observed
#print axioms sample_regular
#print axioms sample_window
#print axioms Joint.observed
#print axioms quantum_limit

end ADM.Gowdy.VolumeKernel
