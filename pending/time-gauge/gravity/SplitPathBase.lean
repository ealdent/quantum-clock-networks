import SplitCap

/-! # Microscopic finite ADM translations -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter Finset
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open SplitLimit


/-- The concrete unshifted evolution in microscopic time. -/
def D (f : R) (j : ℕ) (t : ℝ) : Slice.Pair.Op Space := U f 0 j (t / speed j)

private theorem scaled_law {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {W : ℝ → Slice.Pair.Op H} (hw : Slice.GroupLaw W) (s : ℝ) :
    Slice.GroupLaw (fun t => W (t/s)) where
  joint := hw.joint.comp ((continuous_fst.div_const s).prodMk continuous_snd)
  zero := by rw [zero_div,hw.zero]
  add t r := by rw [add_div,hw.add]
  inner t := hw.inner _

theorem D_law (f : R) (j : ℕ) : Slice.GroupLaw (D f j) :=
  scaled_law (unitary f 0 j) (speed j)

theorem D_norm (f : R) (j : ℕ) (t : ℝ) (x : Space) : ‖D f j t x‖ = ‖x‖ :=
  Recovery.unitary_norm (D_law f j) t x

theorem D_derivative (f : R) (j : ℕ) (t : ℝ) (x : Space) :
    HasDerivAt (fun r => D f j r x) (-Complex.I • D f j t (normalized embed f j x)) t := by
  have hd := (unitary f 0 j).at_time (derivative embed f 0 j x) (t / speed j)
  have he := hd.scomp (h:=fun r : ℝ => r / speed j) t ((hasDerivAt_id' t).div_const (speed j))
  refine he.congr_deriv ?_
  simp only [D,normalized,Pi.zero_apply,Complex.ofReal_zero,zero_smul,sub_zero,
    ContinuousLinearMap.smul_apply,map_smul,one_div]
  rw [smul_comm,←Complex.coe_smul,Complex.ofReal_inv]

theorem normal_add (f g : R) (j : ℕ) :
    W.action (normal (f+g)) j = W.action (normal f) j + W.action (normal g) j := by
  simp only [W.action,grid,Block.wick_scale,Block.wick_collect,Moment.local_weight,sample,
    map_add,Complex.ofReal_add,add_smul,Finset.sum_add_distrib,smul_add]

theorem generator_add (f g : R) (j : ℕ) :
    generator embed (f+g) j = generator embed f j + generator embed g j := by
  apply ContinuousLinearMap.ext
  exact fun x => realizes.dense.induction_on (p:=fun w => generator embed (f+g) j w =
    (generator embed f j + generator embed g j) w) x
    (isClosed_eq (generator embed (f+g) j).continuous
      (generator embed f j + generator embed g j).continuous)
    (fun u => by
      dsimp only
      rw [ContinuousLinearMap.add_apply,generator_test realizes,generator_test realizes,
        generator_test realizes]
      simp only [normalCut,FiniteCut.compress,normal_add,mul_add,add_mul,
        LinearMap.add_apply,map_add])

theorem normalized_add (f g : R) (j : ℕ) :
    normalized embed (f+g) j = normalized embed f j + normalized embed g j := by
  rw [normalized,normalized,normalized,generator_add,smul_add]

#print axioms D
#print axioms D_law
#print axioms D_norm
#print axioms D_derivative
#print axioms normal_add
#print axioms generator_add
#print axioms normalized_add
end ADM.Split.Finite
