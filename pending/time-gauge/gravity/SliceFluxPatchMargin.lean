import SliceFluxPatchClip

/-! # Uniform graph margin and an arbitrarily short smooth flattening -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000

namespace Patch

def size (T b : R) (z p : ℝ) (y : Point) :=
  ∑ i, (p * eval y (chart.d i T) - z * eval y (chart.d i b)) ^ 2

variable {T : R}

/-- The coefficient of the original gradient may shrink anywhere
between zero and one. The remaining height error has a uniform budget. -/
theorem margin (h : Spacelike T) (b : R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z p : ℝ) (y : Point), |z| < δ → p ∈ Icc (0:ℝ) 1 →
      size T b z p y < 1 := by
  let U := {w : ℝ × ℝ × Point | size T b w.1 w.2.1 w.2.2 < 1}
  have ho : IsOpen U := by
    apply isOpen_lt _ continuous_const
    unfold size
    apply continuous_finset_sum
    intro i _
    exact (((continuous_fst.comp continuous_snd).mul
      ((smooth (chart.d i T)).continuous.comp (continuous_snd.comp continuous_snd))).sub
        (continuous_fst.mul ((smooth (chart.d i b)).continuous.comp (continuous_snd.comp continuous_snd)))).pow 2
  have hh : ({0} : Set ℝ) ×ˢ ((Icc (0:ℝ) 1) ×ˢ box 0) ⊆ U := by
    rintro ⟨z,p,y⟩ ⟨hz,hp,_⟩
    change z=0 at hz
    change size T b z p y < 1
    have hpp : p^2 ≤ 1 := pow_le_one₀ hp.1 hp.2
    have ht := h y
    simp only [mag,normal,map_sum,map_pow] at ht
    simp only [size,hz,zero_mul,sub_zero,mul_pow,← Finset.mul_sum]
    exact lt_of_le_of_lt (mul_le_of_le_one_left
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hpp) ht
  obtain ⟨A,B,ha,_,h0,hB,hU⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod (show IsCompact (box 0) from isCompact_Icc)) ho hh
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (ha.mem_nhds (h0 (mem_singleton _)))
  refine ⟨δ,hδ,?_⟩
  intro z p y hz hp
  obtain ⟨v,hv,ev⟩ := representative 0 y
  have hA : z ∈ A := hsub (by rwa [Metric.mem_ball,Real.dist_eq,sub_zero])
  have he : size T b z p v < 1 := hU
    (show (z,p,v) ∈ A ×ˢ B from ⟨hA,hB ⟨hp,hv⟩⟩)
  simpa only [size,ev] using he

def change (T b : R) (ε c : ℝ) : R := T - b * clip ε c T

theorem change_space {b : R} (hb : ∀ y, eval y b ∈ Icc (0:ℝ) 1)
    {δ ε : ℝ} (c : ℝ) (hp : 0 < ε) (he : 2*ε < δ)
    (hm : ∀ z p y, |z| < δ → p ∈ Icc (0:ℝ) 1 → size T b z p y < 1) :
    Spacelike (change T b ε c) := by
  intro y
  let z := eval y (clip ε c T)
  let v := slope ((eval y T-c)/ε)
  have hz : |z| < δ := by
    change |ε * sat ((eval y T-c)/ε)| < δ
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (sat_bound _) hp.le).trans_lt (by linarith)
  have hv : v ∈ Icc (0:ℝ) 1 := slope_bounds _
  have hq : (1 - eval y b * v) ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (mul_le_one₀ (hb y).2 hv.1 hv.2),
      sub_le_self _ (mul_nonneg (hb y).1 hv.1)⟩
  have hd (i : Fin 3) : eval y (chart.d i (change T b ε c)) =
      (1 - eval y b * v) * eval y (chart.d i T) - z * eval y (chart.d i b) := by
    rw [change,map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,map_add,
      map_mul,map_mul,clip_rate hp]
    unfold v z
    ring
  simpa only [mag,normal,map_sum,map_pow,hd,size] using hm z _ y hz hq

#print axioms margin
#print axioms change_space
end Patch
end ADM.Slice.GraphFlux
