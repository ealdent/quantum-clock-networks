import SliceLaunchIsolation

/-! # Testing an operator equality on one marked coordinate -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Ensemble
open Pair Sample Multi
open Sample.Binary (coord site ratio cross response)
open LaunchJensen (average reciprocal)
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {r : ι → ℝ}
  {h m : ℝ} {z : Jet} {k : Fin 3} {l : V →L[ℝ] ℝ}

/-- Equality at a single surface, on a single coordinate and a single
pair of normal deformations, tested on all input vectors. -/
def Spot (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (h : ℝ) (k : Fin 3)
    (R : Surface) (l : V →L[ℝ] ℝ) : Prop :=
  let J := gen F i₀ P h (regular_one site) (regular_zero site)
  let K := gen F i₀ P h (regular_pulse site (k,false)) (regular_zero site)
  let U := raised F i₀ P h (regular_one site) (regular_zero site)
    (regular_pulse site (k,false)) (regular_zero site)
  ∀ v : E,
    let Φ := Sample.Binary.probe (chart F i₀) R (S:=site) (x:=0) (by simp [site]) l v
    ((J*K-K*J) Φ).val R = (U Φ).val R

theorem Pulse.spot (he : Pulse F i₀ P h k) (R : Surface) (l : V →L[ℝ] ℝ) :
    Spot F i₀ P h k R l := by
  intro v Φ
  exact congrArg (fun M : Module.End ℂ ↥(domain (chart F i₀) site E) => (M Φ).val R) he

variable {R : Surface}

theorem Spot.product (he : Spot F i₀ P h k R l) (ht : ∑ i, P i = 1) (hh : h ≠ 0)
    (hg : Good (chart F i₀) site R) (hm : m ≠ 0)
    (hu : ∀ i, l ((jet R 0).2 ((F i).up (jet R 0) (coord k))) = m)
    (hr : ∀ i j, ratio (F j) (F i) (jet R 0) = r i / r j) :
    average P r * reciprocal P r = 1 := by
  apply product_test ht hm hu hr
  intro v
  have ho := he v
  dsimp only at ho
  rw [gen_mixed_probe F i₀ P h hg,raised_probe F i₀ P h hg,Sample.Binary.pulse_slope] at ho
  exact smul_right_injective E (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh)) ho

theorem projective [DecidableEq ι] (hp : ∀ i j, P i * P j = if i = j then P i else 0)
    (F : ι → Frame) (i₀ : ι) (h : ℝ) : Exact F i₀ P h := by
  intro S N M B C hn hb hm hc
  exact Multi.hypersurface _ _ _ _ hn hb hm hc hp
#print axioms Pulse.spot
#print axioms Spot.product
#print axioms projective

end Ensemble

end ADM.Slice
