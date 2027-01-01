import TorusHelixCutoff
import TorusShellRotation
import TorusClipContinuous
import TorusPacketCharge
import TorusOsgoodPhysical

/-! # Translation-invariant position-momentum pairing on the helix ray -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace TorusAtlas.Helix
open scoped Topology
open TorusAtlas.Clip (slots Slots rawQ rawP spin rawQ_cont rawP_cont)
open AntiWick.Infinite.Packet (Labels)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open AntiWick.Infinite.Shell (rotated turnQ turnP)
open LatticeCharge (idx)
open LatticeAtlas (coefficient envelope_pos)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

namespace Signal

/-- Sum both real phase pairs, over both physical polarizations of the helix ray. -/
def correlate (X Y : Slots) : ℝ :=
  ∑ i : Fin 2, (X.2 (ray,i) 0 * Y.2 (ray,i) 0 + X.2 (ray,i) 1 * Y.2 (ray,i) 1)

theorem correlate_cont : Continuous (fun p : Slots × Slots => correlate p.1 p.2) := by
  unfold correlate
  fun_prop

theorem correlate_rotated (j : I) (t : ℝ) (X Y : Slots) :
    correlate (rotated j t X) (rotated j t Y) = correlate X Y := by
  apply Finset.sum_congr rfl
  intro i _
  simp [rotated,spin]
  linear_combination (X.2 (ray,i) 0 * Y.2 (ray,i) 0 + X.2 (ray,i) 1 * Y.2 (ray,i) 1) *
    Real.sin_sq_add_cos_sq ((ray.val j:ℝ)*t)

/-- Squared length of the fixed unit-amplitude template in the stored chart. -/
def weight := correlate (slots TorusAtlas.Helix.oscillation) (slots TorusAtlas.Helix.oscillation)

private theorem active : ∃ i k : Fin 2, (slots TorusAtlas.Helix.oscillation).2 (ray,i) k ≠ 0 := by
  by_contra! h
  have hw : TorusAtlas.Helix.oscillation.2 = 0 := by
    ext j
    change TorusAtlas.Helix.oscillation.2 j = 0
    by_contra hj
    let y : Params := (0,(0,1),0)
    have hy : (lift y).2.1 = TorusAtlas.Helix.oscillation := by simp [lift_apply,put_apply,y]
    have he : j.1 = ray := TorusAtlas.Helix.support y j (by
      rw [hy,coefficient]
      exact mul_ne_zero (envelope_pos _).ne' hj)
    rcases j with ⟨r,i,k⟩
    change r = ray at he
    subst r
    exact hj (h i k)
  have ha : TorusAtlas.Helix.oscillation.1 = 0 := by
    simp [TorusAtlas.Helix.oscillation,polarized,Fin.sum_univ_two,TorusAtlas.modeUnit,TorusAtlas.wave]
  have ho : TorusAtlas.Helix.oscillation = 0 := Prod.ext ha hw
  have he := frame_oscillation
  rw [ho,map_zero] at he
  have ht := congrArg (fun A : Tensor R => eval 0 (A 1 1)) he
  simp [screw] at ht

theorem weight_pos : 0 < weight := by
  obtain ⟨i,k,h⟩ := active
  unfold weight correlate
  refine Finset.sum_pos' (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    ⟨i,Finset.mem_univ _,?_⟩
  fin_cases k
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)

theorem slots_put (x : TorusAtlas.Helix.Plane) (i k : Fin 2) :
    (slots (put x)).2 (ray,i) k = x.2 * (slots TorusAtlas.Helix.oscillation).2 (ray,i) k := by
  simp [put_apply,slots,anisotropy]

theorem correlate_put (x y : TorusAtlas.Helix.Plane) :
    correlate (slots (put x)) (slots (put y)) = x.2 * y.2 * weight := by
  simp only [weight,correlate,Finset.mul_sum,slots_put]
  exact Finset.sum_congr rfl fun i _ => by ring

#print axioms weight_pos
#print axioms correlate_put
#print axioms correlate_rotated

end Signal

end ADM.Quantum.Motion.Moving
