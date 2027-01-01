import SliceLaunchPulse
import SliceConePositiveBase

/-! # Directional operator identities from the three sine pulses -/
noncomputable section
namespace ADM.Slice.Cone
open Pair
open Sample.Binary (cross ratio coord)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1200000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {h : ℝ} {z : Jet}
  {l : Cov} {d w : ι → ℝ}

theorem expand (l : Cov) : l = ∑ k, l (TorusSpace.axis k) • coord k := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ k, v k • TorusSpace.axis k := by
    ext i
    simp [Finset.sum_apply,TorusSpace.axis]
  conv => lhs; rw [hv]
  simp only [map_sum,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    coord,ContinuousLinearMap.proj_apply,map_smul,smul_eq_mul,mul_comm]

/-- The pulse equations at a common jet are linear in the incoming covector,
even with an independently chosen test of the outgoing spacetime vector. -/
theorem directional (hh : h ≠ 0) (hz : z ∈ Multi.common F)
    (he : ∀ k, Ensemble.Pulse F i₀ P h k) (v : E) (m : V →L[ℝ] ℝ) (l : Cov) :
    (∑ i, ∑ j, (m (z.2 (cross (F j) (F i) z l)):ℂ) • ((P i * P j) v)) =
      ∑ i, (m (z.2 ((F i).up z l)):ℂ) • P i v := by
  let L : Cov →L[ℝ] E := ∑ i, ∑ j,
    ((m.comp z.2).comp (ratio (F j) (F i) z • (F j).up z)).smulRight ((P i * P j) v)
  let R : Cov →L[ℝ] E := ∑ i, ((m.comp z.2).comp ((F i).up z)).smulRight (P i v)
  have eqn (p : Cov) : L p = R p ↔
      (∑ i, ∑ j, (m (z.2 (cross (F j) (F i) z p)):ℂ) • ((P i * P j) v)) =
      ∑ i, (m (z.2 ((F i).up z p)):ℂ) • P i v := by
    simp only [L,R,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,cross,ratio,Complex.coe_smul]
  have col (k : Fin 3) := (eqn (coord k)).mpr (Multi.pulse_identity F i₀ P hh hz k (he k) v m)
  apply (eqn l).mp
  rw [expand l,map_sum,map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul,map_smul,col]

/-- A general input direction and matching spatial test give the ordered
weighted-product equation. No positivity, normalization or commutation of P is used. -/
theorem read (hh : h ≠ 0) (hz : z ∈ Multi.common F) (he : ∀ k, Ensemble.Pulse F i₀ P h k)
    (hd : ∀ i, 0 < d i)
    (hr : ∀ i j, ratio (F j) (F i) z = d i / d j)
    (hw : ∀ i, l ((F i).up z l) = w i)
    (hs : ∀ v, (z.2 v).2 = v) :
    weighted Finset.univ P d * weighted Finset.univ P (fun i => w i / d i) =
      weighted Finset.univ P w := by
  apply ContinuousLinearMap.ext
  intro v
  let m : V →L[ℝ] ℝ := l.comp (ContinuousLinearMap.snd ℝ ℝ X)
  have hm (x : X) : m (z.2 x) = l x := congrArg l (hs x)
  have hl (i j : ι) : m (z.2 (cross (F j) (F i) z l)) = d i * (w j / d j) := by
    rw [hm]
    change l (ratio (F j) (F i) z • (F j).up z l) = _
    rw [map_smul,smul_eq_mul,hr,hw]
    field_simp [(hd j).ne']
  have hu := directional hh hz he v m l
  simp only [hl,hm,hw] at hu
  rw [weighted,weighted,weighted,Finset.sum_mul,ContinuousLinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hu.trans ?_)
  · rw [Finset.mul_sum,ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,smul_smul,Complex.ofReal_mul]
  · simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]

#print axioms expand
#print axioms directional
#print axioms read

end ADM.Slice.Cone
