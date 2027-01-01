import GowdyVolumeUVExcitedCompare

/-! # High harmonics propagate with their free phases

The comparison holds for every fixed oscillator vector and in fact
along any converging family of vectors. The scale may vary with the
harmonic, provided the absolute frequency tends to infinity. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open Weyl (phase)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

theorem dressed_free_limit {ι : Type*} {l : Filter ι} {k a b : ι → ℝ} {n : ι → ℕ} {T : ℝ}
    (hw : Tendsto (fun i => |omega (k i) (n i)|) l atTop)
    (ht : ∀ᶠ i in l, |a i| ≤ T ∧ |b i| ≤ T)
    {x : ι → Oscillator} {X : Oscillator} (hx : Tendsto x l (𝓝 X)) :
    Tendsto (fun i => ‖dressed (k i) (a i) (b i) (n i) (x i) -
      freeOp (-(transit (a i) (b i) (n i) / k i)) X‖) l (𝓝 0) := by
  have hp := (small_phase hw ht).smul hx
  rw [one_smul] at hp
  refine (localOp_free_limit hw ht hp).congr' ?_
  filter_upwards [hw.eventually_gt_atTop 0] with i hi
  have hk : k i ≠ 0 := by
    intro hz
    simp [omega,hz] at hi
  have he : omega (k i) (n i) * (Real.exp (a i) - Real.exp (b i)) =
      -(transit (a i) (b i) (n i) / k i) := by
    rw [omega,transit]
    ring
  rw [map_smul,dressed,phased_apply,bare_apply hk,he]

theorem dressed_free {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (x : Oscillator) :
    Tendsto (fun n : ℕ => ‖dressed k a b n x - freeOp (-(transit a b n / k)) x‖)
      atTop (𝓝 0) := by
  have ht : ∀ᶠ _n : ℕ in atTop, |a| ≤ max |a| |b| ∧ |b| ≤ max |a| |b| :=
    Eventually.of_forall fun _ => ⟨le_max_left _ _,le_max_right _ _⟩
  exact dressed_free_limit (k := fun _ => k) (a := fun _ => a) (b := fun _ => b)
    (n := fun i => i) (omega_abs_atTop hk) ht (tendsto_const_nhds (x := x))

theorem dressed_occupation {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => ‖dressed k a b n (ket j) -
      phase (-(transit a b n / k)) ^ j • ket j‖) atTop (𝓝 0) := by
  simpa only [freeOp_ket] using dressed_free hk a b (ket j)

theorem dressed_excited {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    Tendsto (fun n : ℕ => ‖dressed k a b n (ket 1) -
      phase (-(transit a b n / k)) • ket 1‖) atTop (𝓝 0) := by
  simpa only [pow_one] using dressed_occupation hk a b 1

#print axioms dressed_free_limit
#print axioms dressed_free
#print axioms dressed_occupation
#print axioms dressed_excited

end ADM.Gowdy.VolumeUV
