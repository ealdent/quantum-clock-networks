import GowdyVolumeUVFieldDisturbTail

/-! # Vanishing overlap of the unread finite instrument with every fixed state

The estimates comparing two pairs of vectors are uniform in the number
of recorded bits. This allows approximation in the full Hilbert space
by vectors with a vacuum tail.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
open Product (Op)
open MeasureTheory VolumeUVDirect

theorem retain_nonneg (b : ℝ) (N : ℕ) (x y : State) : 0 ≤ retain b N x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem retain_le (b : ℝ) (N : ℕ) (x y : State) :
    retain b N x y ≤ ‖x‖^2 * ‖y‖^2 := by
  rw [retain,mul_comm,← (instrument b N).unit x,Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private theorem four_bound (z u v : ℂ) :
    ‖z + u + v‖^2 ≤ 4 * ‖z‖^2 + 4 * ‖u‖^2 + 2 * ‖v‖^2 := by
  have h (a b : ℂ) : ‖a+b‖^2 ≤ 2*‖a‖^2 + 2*‖b‖^2 := by
    have hp := parallelogram_law_with_norm ℂ a b
    linarith only [hp,sq_nonneg ‖a-b‖]
  linarith only [h z u, h (z+u) v]

theorem retain_compare (b : ℝ) (N : ℕ) (x y u v : State) :
    retain b N x y ≤ 4 * retain b N u v +
      (4 * (‖u‖^2 * ‖y-v‖^2) + 2 * (‖x-u‖^2 * ‖y‖^2)) := by
  let T := (instrument b N).branch
  have h (e : Fin N → Bool) :
      ‖⟪y,T e x⟫_ℂ‖^2 ≤ 4 * ‖⟪v,T e u⟫_ℂ‖^2 +
        4 * ‖⟪y-v,T e u⟫_ℂ‖^2 + 2 * ‖⟪y,T e (x-u)⟫_ℂ‖^2 := by
    have he := four_bound ⟪v,T e u⟫_ℂ ⟪y-v,T e u⟫_ℂ ⟪y,T e (x-u)⟫_ℂ
    rw [← inner_add_left,add_sub_cancel,← inner_add_right,← map_add,add_sub_cancel] at he
    exact he
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ => h e)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at hs
  change retain b N x y ≤ 4 * retain b N u v + 4 * retain b N u (y-v) +
    2 * retain b N (x-u) y at hs
  linarith only [hs,retain_le b N u (y-v),retain_le b N (x-u) y]

/-- For fixed input and fixed test, discarding all the bits leaves
asymptotically zero weight on the test vector. Neither needs normalization. -/
theorem retain_limit (b : ℝ) (x y : State) :
    Tendsto (fun N => retain b N x y) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun t ht => Eventually.of_forall fun N =>
    ht.trans_le (retain_nonneg b N x y),?_⟩
  intro ε hε
  obtain ⟨u,hu,htu⟩ := mem_closure_iff_seq_limit.mp (tail_dense x)
  obtain ⟨v,hv,htv⟩ := mem_closure_iff_seq_limit.mp (tail_dense y)
  let E (n : ℕ) := 4 * (‖u n‖^2 * ‖y-v n‖^2) + 2 * (‖x-u n‖^2 * ‖y‖^2)
  have he : Tendsto E atTop (𝓝 0) := by
    have h₁ := (htu.norm.pow 2).mul (((tendsto_const_nhds (x := y)).sub htv).norm.pow 2)
    have h₂ := (((tendsto_const_nhds (x := x)).sub htu).norm.pow 2).mul
      (tendsto_const_nhds (x := ‖y‖^2))
    simpa only [E,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_mul,mul_zero,add_zero] using (h₁.const_mul 4).add (h₂.const_mul 2)
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  obtain ⟨M,hM⟩ := hu n
  obtain ⟨L,hL⟩ := hv n
  have ht := (hM.mono (le_max_left M L)).retain_limit (hL.mono (le_max_right M L)) b
  have hh : Tendsto (fun N => 4 * retain b N (u n) (v n) + E n) atTop (𝓝 (E n)) := by
    simpa only [mul_zero,zero_add] using (ht.const_mul 4).add_const (E n)
  filter_upwards [hh.eventually (gt_mem_nhds hn)] with N hN
  exact (retain_compare b N x y (u n) (v n)).trans_lt hN

#print axioms retain_nonneg
#print axioms retain_le
#print axioms retain_compare
#print axioms retain_limit

end ADM.Gowdy.VolumeUV.Field
