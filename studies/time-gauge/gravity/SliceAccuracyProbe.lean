import SliceAccuracyProbeFinite

/-! # A physical commutator residual equals the action of its coefficient row -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
open Sample.Binary (coord cross site inclined probe)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {z : Jet}

open Sample.Binary (inclined_good pulse_slope inclined_origin)
variable [Fintype ι] {P : ι → Op E}

/-- Actual values of the ordered commutator and its raised counterpart on
the centered coordinate of the marked affine surface, subtracted in that order. -/
def residual (T : Test F) (P : ι → Op E) (i₀ : ι) (h : ℝ) (v : E) : E :=
  let R := inclined T.z
  let J := Multi.gen F i₀ P h (regular_one site) (regular_zero site)
  let K := Multi.gen F i₀ P h (regular_pulse site (T.k,false)) (regular_zero site)
  let U := Multi.raised F i₀ P h (regular_one site) (regular_zero site)
    (regular_pulse site (T.k,false)) (regular_zero site)
  let Φ := probe (Multi.chart F i₀) R (S:=site) (x:=0) (by simp [site]) T.m v
  ((J*K-K*J) Φ).val R - (U Φ).val R

private theorem insert_total (ht : ∑ i, P i = 1) (a : ι → ℂ) (v : E) :
    ∑ j, a j • P j v = ∑ i, ∑ j, a j • ((P i * P j) v) := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.smul_sum,← ContinuousLinearMap.sum_apply,← Finset.sum_mul,ht,one_mul]

theorem residual_eq (ht : ∑ i, P i = 1) (T : Test F) (i₀ : ι) (h : ℝ) (v : E) :
    residual T P i₀ h v = (h:ℂ)^2 • (action P (raw T)) v := by
  have hg := inclined_good (f:=Multi.chart F i₀) T.hz
  dsimp only [residual]
  rw [Multi.gen_mixed_probe F i₀ P h hg,Multi.raised_probe F i₀ P h hg,← smul_sub]
  simp only [pulse_slope,inclined_origin]
  rw [insert_total ht (fun j => (T.m (T.z.2 ((F j).up T.z (coord T.k))):ℂ)) v]
  change _ = (h:ℂ)^2 • (∑ i, ∑ j, ((raw T (i,j)):ℂ) • (P i * P j)) v
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  simp only [raw,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib]

theorem residual_norm (ht : ∑ i, P i = 1) (T : Test F) (i₀ : ι) (h : ℝ) (v : E) :
    ‖residual T P i₀ h v‖ = h^2 * ‖(action P (raw T)) v‖ := by
  rw [residual_eq ht,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

#print axioms residual_eq
#print axioms residual_norm
end ADM.Slice.Accuracy
