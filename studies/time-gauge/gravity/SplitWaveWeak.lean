import SplitWaveAlias
import SplitWeakAxial

/-! # Weak loss of the vacuum equation is independent of aliasing -/
noncomputable section
namespace ADM.Split.WaveTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open KernelMove (D0)
open MixTest (cost signal initial point_dual)
variable {d : ℝ} {n : ℕ}

open AliasCost (profile f)
open WeakAxial (sequence limitData)

theorem same_seed (j : ℕ) (A : ℝ) :
    initial (profile j A) = sequence A (j+10) := rfl

theorem weak_seed (A : ℝ) (g : R) (a : Slot × Bool) :
    Tendsto (fun j => avg (g * initial (profile j A) a)) atTop
      (𝓝 (avg (g * limitData A a))) :=
  (WeakAxial.weak A g a).comp (tendsto_atTop_mono
    (f := fun j : ℕ => j) (g := fun j => j+10) (fun j => Nat.le_add_right j 10) tendsto_id)

/-- Refining away the alias does not repair the continuum weak constraint. -/
theorem separate (d : ℕ → ℝ) (hd : ∀ n, d n ≠ 0) {A : ℝ} (ha : A ≠ 0) :
    (∀ j, (∀ g, Torus.flat.H (state (initial (profile j A))) (minimal 0) Torus.cell g = 0) ∧
      (∀ X, Torus.flat.D (state (initial (profile j A))) Torus.cell X = 0) ∧
      ∀ n, W.index j < n → signal n (d n) (profile j A) (normal f) = 0 ∧
        signal n (d n) (profile j A) (Laplace.normalEdge f) = 0) ∧
    (∀ g a, Tendsto (fun j => avg (g * initial (profile j A) a)) atTop
      (𝓝 (avg (g * limitData A a)))) ∧
    (∀ X, Torus.flat.D (state (limitData A)) Torus.cell X = 0) ∧
    Torus.flat.H (state (limitData A)) (minimal 0) Torus.cell 1 < 0 :=
  ⟨fun j => ⟨(WeakAxial.vacuum A (j+10)).1, (WeakAxial.vacuum A (j+10)).2,
    fun _ hn => fine hn (hd _) A⟩, weak_seed A, WeakAxial.shift_limit A,
    WeakAxial.uniform_negative ha⟩

#print axioms same_seed
#print axioms weak_seed
#print axioms separate

end ADM.Split.WaveTest
