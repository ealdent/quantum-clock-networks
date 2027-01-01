import GowdyVolumeKernelPositive
import GowdyVolumeGramLaw

/-! # Physical kernels with an expectation bound only -/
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

open VolumeGramLaw VolumeLimit
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {N : ℕ} [NeZero N] (A : Lattice N E) (v : fixed A)

theorem finite (hD : 0 ≤ D) (hs : 0 < s) (hn : ‖v‖ = 1)
    (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) :
    Finite (4*D) s (kernel A v s) := by
  refine ⟨fun x => bounded A v hn _ _ _, ?_, fun p q => initial A v hn _ _,
    fun t p => diagonal A v hn t _,fun t p q => hermitian A v t _ _,
    fun t F w => positive A v t F (fun p => s+p) w,?_⟩
  · intro x y
    refine le_trans ?_ (crop_variation (by positivity : 0 ≤ 4*D) s x y)
    exact signed_offsets A v hD hs (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) (le_max_left _ _) hn hi x.1 y.1
  · intro h a b hh hab hb F hp w
    have he : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ 4*D*(s/2)^2 := hi.trans_eq (by ring)
    apply divided_positive A v hh hab hb (by positivity : 0 ≤ 4*D)
      (by positivity : 0 < s/2) hn he F _ w
    intro p h
    linarith [hp p h]

theorem sublimit {F : ℕ → Plane → ℝ} {f : Plane → ℝ} {φ : ℕ → ℕ}
    (hf : Limit D F f) (hφ : StrictMono φ) : Limit D (F ∘ φ) f := by
  refine ⟨hf.controls,hf.speed,fun p => (hf.pointwise p).comp hφ.tendsto_atTop,?_⟩
  intro h hh
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  exact hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hf.uniform h hh) ε hε)

#print axioms finite
#print axioms sublimit

end ADM.Gowdy.VolumeKernel
