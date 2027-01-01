import LatticeChargeSmooth

/-! # All first-order shift equations vanish

The constant-shift obstruction at order two is invisible to the full
first variation, even when all smooth shifts are tested. -/
noncomputable section
namespace ADM.Quantum.LatticeCharge
open TorusSpace Wheeler Filter
open TensorForm (Index Ray vector)
open LatticeTT (mode pol)
open HJ (rescale background movedMomentum movedTangent)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

theorem tangent_variation {z : ℝ → Q} {v : Fields J}
    (hv : project region.flip v = v)
    (hq : ∀ i, JetVariation (fun t => (z t).val i) (v i)) (X : Vec R) (i : J) :
    Variation (fun t => (tangent X).X (z t) i) ((tangent X).dX (z 0) v i) :=
  (label_variation hv hq (pack (Symbol.v metric scalar (fun k => region.constant (X k))) i)).base

theorem first_variation (c : ℝ) (X : Vec R) {z : ℝ → Q} {P : ℝ → Fields J}
    {v p : Fields J} (hP : P 0 = movedMomentum c (z 0) 0)
    (hv : project region.flip v = v)
    (hq : ∀ i, JetVariation (fun t => (z t).val i) (v i))
    (hp : ∀ i, Variation (fun t => P t i) (movedTangent c (z 0) v p i)) :
    HasDerivAt (fun t => spatial (z t) (P t) X) (spatial (z 0) p X) 0 := by
  let W := fun t => P t - c • HJ.momentumAt (z t) HJ.volume
  have hW : W 0 = 0 := by simp only [W,hP,movedMomentum,add_zero,sub_self]
  have hw (i : J) : Variation (fun t => W t i) (p i) := by
    have d := (hp i).sub ((volume_momentum_variation hv hq i).smul c)
    simpa only [W,movedTangent,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,
      add_sub_cancel_left] using d
  have e (t : ℝ) : spatial (z t) (P t) X = spatial (z t) (W t) X := by
    exact (congrArg (fun w => spatial (z t) w X)
      (show movedMomentum c (z t) (W t) = P t from add_sub_cancel _ _)).symm.trans
        (spatial_move _ _ _ _)
  simp only [e]
  simp only [spatial,pairing_def]
  apply HasDerivAt.fun_sum
  intro i _
  have d := ((hw i).mul (tangent_variation hv hq X i)).average
  simpa only [hW,Pi.zero_apply,zero_mul,add_zero] using d

theorem Extension.linear {s c : ℝ} {S : Finset Site} {x p : Data}
    {z : ℝ → Q} {P : ℝ → Fields J}
    (h : Extension s c S x p z P) (X : Vec R) :
    HasDerivAt (fun t => spatial (z t) (P t) X) 0 0 := by
  have e := first_variation c X (z := z) (P := P)
    (v := Real.exp s • synth S x) (p := Real.exp (-s) • synth S p)
    h.initial (by rw [map_smul,projected_synth])
    (fun i => (h.config i).jets) (fun i => (h.momentum i).jets.base)
  rwa [h.start,first_shift] at e

#print axioms tangent_variation
#print axioms first_variation
#print axioms Extension.linear
end ADM.Quantum.LatticeCharge
