import SliceConeCharacteristicBase
import SliceConeSplit
import SliceConeOblique

/-! # From the three pulse equations to the local characteristic identity -/
noncomputable section
namespace ADM.Slice.Cone
open Pair Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1500000

theorem characteristic_rescale {r u m t b w : ℝ} (hm : 0 ≤ m)
    (hs : 0 < b*r) (hb : b^2 = (r-t*u)^2 - t^2*m) (hw : b^2*w = m*r^2) :
    r * Real.sqrt (quad (upper r u m) (lower r u m) t) = b ∧
    r^2 * (upper r u m - lower r u m)^2 / quad (upper r u m) (lower r u m) t = 4*w := by
  have hr : r ≠ 0 := right_ne_zero_of_mul hs.ne'
  have hn : b ≠ 0 := left_ne_zero_of_mul hs.ne'
  have hx : 0 ≤ m / r^2 := div_nonneg hm (sq_nonneg _)
  have hq : quad (upper r u m) (lower r u m) t = b^2 / r^2 := by
    unfold quad upper lower
    calc
      _ = (1-t*(u/r))^2 - t^2 * Real.sqrt (m/r^2)^2 := by ring
      _ = _ := by
        rw [Real.sq_sqrt hx,hb]
        field_simp
  have hd : (upper r u m - lower r u m)^2 = 4 * (m/r^2) := by
    unfold upper lower
    calc
      _ = 4 * Real.sqrt (m/r^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hx]
  have hbr : 0 < b / r := by
    rw [show b/r = b*r/r^2 by field_simp]
    exact div_pos hs (sq_pos_of_ne_zero hr)
  constructor
  · rw [hq,← div_pow,Real.sqrt_sq hbr.le,mul_div_cancel₀ _ hr]
  · rw [hq,hd]
    field_simp
    nlinarith only [hw]

private theorem component_nonneg {f : Frame} {z : Jet} (hz : z ∈ f.dom) (l : Cov) :
    0 ≤ l (f.up z l) := by
  by_cases h : f.up z l = 0
  · rw [h,map_zero]
  · rw [← f.raise z hz l]
    exact (f.pos z hz _ h).le

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {h : ℝ} {z : Jet}

private theorem four (P : ι → Op E) (x : ι → ℝ) :
    weighted Finset.univ P (fun i => 4*x i) = (4:ℂ) • weighted Finset.univ P x := by
  simp only [weighted,Finset.smul_sum,smul_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]

/-- In a frame adapted to any common jet the three exact pulses imply the
local operator identity in every spatial covector direction. Time orientation
may vary among the frames. No positivity or commutativity of the operators is used. -/
theorem characteristic (hh : h ≠ 0) (hz : z ∈ Multi.common F)
    (he : ∀ k, Ensemble.Pulse F i₀ P h k) (l : Cov) :
    let r i := timeForm (F i₀) z ((F i).n z)
    let u i := l (pull (F i₀) z ((F i).n z))
    let m i := l ((F i).up z l)
    LocalLaw Finset.univ P r (fun i => upper (r i) (u i) (m i))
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
  unfold LocalLaw
  filter_upwards [hs] with t ht
  obtain ⟨hz',hsign,hr,hsq,hw⟩ := ht
  let d i := speedAt (F i) z e π α l t
  let w i := l ((F i).up (slant z e l t) l)
  have hd (i : ι) : d i ≠ 0 := left_ne_zero_of_mul (hsign i).ne'
  have hq := read_pull (l:=l) (w:=w) hh hz' he hd hr (fun _ => rfl) (ha.proj_slant l t)
  have hval (i : ι) : freq r a b t i = d i ∧ symbol r a b t i = 4 * w i :=
    characteristic_rescale (component_nonneg (hz i) l) (hsign i) (hsq i) (hw i)
  have hf : freq r a b t = d := funext fun i => (hval i).1
  have hg : symbol r a b t = fun i => 4*w i := funext fun i => (hval i).2
  change weighted Finset.univ P (freq r a b t) *
    weighted Finset.univ P (fun i => symbol r a b t i / freq r a b t i) =
      weighted Finset.univ P (symbol r a b t)
  rw [hf,hg,show (fun i => 4*w i/d i) = (fun i => 4*(w i/d i)) from
    funext fun i => mul_div_assoc _ _ _,four,four,mul_smul_comm,hq]

#print axioms characteristic
end ADM.Slice.Cone
