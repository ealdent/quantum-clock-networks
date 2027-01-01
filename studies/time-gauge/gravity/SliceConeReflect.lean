import SliceConeAngle
import SliceConeRestrict

/-! # Reversing a tilt exchanges the two characteristic directions -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cone
open Pair
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r a b : ι → ℝ} {S T : Finset ι} {i j : ι}
  {s t M A B : ℝ}

theorem LocalLaw.reflect (h : LocalLaw S P r a b) :
    LocalLaw S P r (fun i => -b i) (fun i => -a i) := by
  have hc : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).neg
  filter_upwards [hc.eventually h] with t ht
  have hq (i : ι) : quad (-b i) (-a i) t = quad (a i) (b i) (-t) := by
    unfold quad
    ring
  have hf : freq r (fun i => -b i) (fun i => -a i) t = freq r a b (-t) := by
    funext i
    simp only [freq,hq]
  have hd : symbol r (fun i => -b i) (fun i => -a i) t = symbol r a b (-t) := by
    funext i
    simp only [symbol,hq,neg_sub_neg]
  rw [hf,hd]
  exact ht

theorem reading_max (ha : a i = M) (hb : b j < a j) (hr : r i ≠ 0)
    (he : reading r a b M i = reading r a b M j) (hi : b i < a i) :
    a i = a j ∧ (b i = b j → r i = r j) := by
  have hj : a j = M := by
    by_contra hn
    exact reading_ne ha hi hr (he.trans (reading_eq_zero hn))
  refine ⟨ha.trans hj.symm,fun h => ?_⟩
  rw [reading,reading,if_pos ha,if_pos hj,ha.trans hj.symm,h] at he
  exact mul_right_cancel₀ (core_pos hj.le hb (left_mem_Icc.mpr zero_le_one)).ne' he
#print axioms LocalLaw.reflect
#print axioms reading_max

end Cone

end ADM.Slice
