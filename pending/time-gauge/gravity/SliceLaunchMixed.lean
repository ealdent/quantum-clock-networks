import SliceLaunchMixedSum
import SliceBinaryGenWitness

/-! # A necessary mixed-frame identity at every admissible immersion jet -/
noncomputable section
namespace ADM.Slice.Multi
open Filter Pair Sample Deformation
open Sample.Binary (probe cross mixed_normal)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {x : X} {A : Surface} {N M : X → ℝ}
  {f g : Frame} {U W : Surface → Surface}

open Sample.Binary (site coord inclined inclined_good pulse_slope inclined_origin)

variable {ι : Type*} [Fintype ι] (F : ι → Frame) (i₀ : ι) (P : ι → Op E)
  {h : ℝ} {z : Jet}

/-- At one site the affine germ realizes any common admissible jet.
A single positive sine pulse gives one column of the ordered equation. -/
theorem pulse_identity (hh : h ≠ 0) (hz : z ∈ common F) (k : Fin 3)
    (he : let J := gen F i₀ P h (regular_one site) (regular_zero site)
          let K := gen F i₀ P h (regular_pulse site (k,false)) (regular_zero site)
          J*K-K*J = raised F i₀ P h (regular_one site) (regular_zero site)
            (regular_pulse site (k,false)) (regular_zero site))
    (ψ : E) (m : V →L[ℝ] ℝ) :
    (∑ i, ∑ j, (m (z.2 (cross (F j) (F i) z (coord k))):ℂ) • ((P i * P j) ψ)) =
      ∑ i, (m (z.2 ((F i).up z (coord k))):ℂ) • P i ψ := by
  have ha := inclined_good (f:=chart F i₀) hz
  have hx : (0:X) ∈ site := by simp [site]
  have hd := gen_mixed_probe F i₀ P h ha hx (regular_pulse site (k,false)) m ψ
  dsimp only at he
  rw [he,raised_probe F i₀ P h ha hx (regular_pulse site (k,false)) m ψ] at hd
  simp only [pulse_slope,inclined_origin] at hd
  exact smul_right_injective E (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh)) hd.symm

#print axioms pulse_identity
end ADM.Slice.Multi
