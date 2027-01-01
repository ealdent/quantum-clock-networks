import SliceAccuracyPeel
import SliceAccuracyProbe
import SliceConeCharacteristic
import SliceConeTiltBase

/-! # Directional tilt rows lie in the space controlled by affine measurements -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}

theorem propagate {B : Submodule ℝ (Row ι)} (hz : z ∈ Multi.common F)
    (hprobe : ∀ T : Test F, T.z.1 = z.1 → raw T ∈ B) (i₀ : ι) {l : Cov} (hl : l ≠ 0) :
    let r i := timeForm (F i₀) z ((F i).n z)
    let u i := l (pull (F i₀) z ((F i).n z))
    let m i := l ((F i).up z l)
    LocalControl (B) Finset.univ r (fun i => upper (r i) (u i) (m i))
      (fun i => lower (r i) (u i) (m i)) := by
  intro r u m
  let a i := upper (r i) (u i) (m i)
  let b i := lower (r i) (u i) (m i)
  let e := (F i₀).n z
  let π := pull (F i₀) z
  let α := timeForm (F i₀) z
  have ho := hz i₀
  have ha : Adapted z e π α :=
    ⟨pull_space ho,pull_normal ho,timeForm_space ho,timeForm_normal ho⟩
  have hs := slant_signed F ha l hz
  dsimp only at hs
  unfold LocalControl
  filter_upwards [hs] with t ht
  obtain ⟨hz',hsign,hr,hsq,hw⟩ := ht
  let d i := speedAt (F i) z e π α l t
  let w i := l ((F i).up (slant z e l t) l)
  have hval (i : ι) : freq r a b t i = d i ∧ symbol r a b t i = 4 * w i :=
    characteristic_rescale (mass_pos (hz i) hl).le (hsign i) (hsq i) (hw i)
  have hf : freq r a b t = d := funext fun i => (hval i).1
  have hg : symbol r a b t = fun i => 4*w i := funext fun i => (hval i).2
  let m' : V →L[ℝ] ℝ := l.comp π
  have hp (v : X) : m' ((slant z e l t).2 v) = l v := congrArg l (ha.proj_slant l t v)
  have hrow : lawRow Finset.univ r a b t = (4:ℝ) • directed hz' l m' := by
    unfold lawRow
    rw [hf,hg]
    funext ⟨i,j⟩
    simp only [coeff,masked_mem _ (Finset.mem_univ _),Pi.smul_apply,smul_eq_mul,
      directed,hp]
    change d i * (4*w j / d j) - 4*w j =
      4*(l (Sample.Binary.ratio (F j) (F i) (slant z e l t) •
        (F j).up (slant z e l t) l) - w j)
    rw [map_smul,smul_eq_mul,hr]
    change d i * (4*w j / d j) - 4*w j = 4*(d i / d j * w j - w j)
    ring
  rw [hrow]
  rw [directed_eq]
  exact (B).smul_mem _ (Submodule.sum_mem _ fun k _ =>
    (B).smul_mem _ (hprobe _ rfl))
#print axioms propagate

end Accuracy

end ADM.Slice
