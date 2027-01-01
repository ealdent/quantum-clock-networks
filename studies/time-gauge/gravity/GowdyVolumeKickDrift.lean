import GowdyVolumeKickBase

/-! # The momentum drift makes no contribution at launch

On a pinned vector the instantaneous interaction agrees with a sum
of translation-invariant kinetic terms. Their exact commutation with
the drift kills the expectation of the commutator. -/
noncomputable section
namespace ADM.Gowdy.VolumeKick
open VolumeRotor VolumeGraph VolumeAccel VolumeTrial
open VolumeProp (U)
open VolumePhase (μ)
open scoped InnerProductSpace
set_option maxHeartbeats 440000
set_option maxRecDepth 3250
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η : ℝ} (hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "v₀" => state N m δ η hbar

variable {x : Space N m}

/-- The bare momentum squares of the second field. -/
def bare (B : VolumeGraph.Lattice N (Space N m)) :=
  (2*Real.pi*spacing N) • ∑ i, square (B.M i)

private theorem bare_sa (B : VolumeGraph.Lattice N (Space N m)) :
    IsSelfAdjoint (bare B) := by
  apply IsSelfAdjoint.smul (show IsSelfAdjoint (2*Real.pi*spacing N) from rfl)
  rw [IsSelfAdjoint,star_sum]
  exact Finset.sum_congr rfl fun i _ => (square_sa _).star_eq

private theorem kinetic_sa (B : VolumeGraph.Lattice N (Space N m)) :
    IsSelfAdjoint (kinetic B) := by
  apply IsSelfAdjoint.smul (show IsSelfAdjoint (2*Real.pi*spacing N) from rfl)
  rw [IsSelfAdjoint,star_sum]
  exact Finset.sum_congr rfl fun i _ => (square_sa _).star_eq

private theorem bare_P (x : Space N m) : bare A (P A x) = P A (bare A x) := by
  have h (j : ZMod N) (v : Space N m) : (A).M j (P A v) = P A ((A).M j v) :=
    momentum_P δ η hbar η j (0,1) v
  rw [bare,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ← Complex.coe_smul,← Complex.coe_smul,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sum_apply,map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [square,(M_sa δ η hbar j).star_eq,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,h,h]

theorem Pinned.growing (h : Pinned x) :
    VolumeAccel.growing A x = bare A x := by
  rw [VolumeAccel.growing,bare,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hq := (h.fields (δ := δ) (η := η) hbar i).1
  have hd := h.down_M (δ := δ) (η := η) hbar i
  rw [movingPart,ContinuousLinearMap.add_apply,square,ContinuousLinearMap.mul_apply,
    hq,map_zero,zero_add,square,star_mul,(down_sa δ η hbar i).star_eq]
  simp only [ContinuousLinearMap.mul_apply,hd,square]

theorem Pinned.instant (h : Pinned x) :
    C A 0 x = (kinetic A + bare A) x := by
  have hs (i : ZMod N) : staticPart A i x = square ((A).p i) x := by
    have hψ := (h.fields (δ := δ) (η := η) hbar i).2
    rw [staticPart,ContinuousLinearMap.add_apply,square,square,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,hψ,map_zero,map_zero,add_zero]
  have hc : C A 0 = permanent A + VolumeAccel.growing A := by
    rw [C_split,Real.exp_zero,one_pow,one_smul]
    rfl
  rw [hc,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    h.growing hbar,permanent,kinetic,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sum_apply]
  exact congrArg (fun z : Space N m => (2*Real.pi*spacing N) • z + bare A x)
    (Finset.sum_congr rfl fun i _ => hs i)

private theorem commute_mean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {D F B : E →L[ℂ] E} {u : E} (hF : IsSelfAdjoint F)
    (hB : IsSelfAdjoint B) (h : F u = B u) (hc : B (D u) = D (B u)) :
    ⟪u,D (F u) - F (D u)⟫_ℂ = 0 := by
  have he : ⟪F u,D u⟫_ℂ = ⟪u,F (D u)⟫_ℂ := hF.isSymmetric _ _
  have hb : ⟪B u,D u⟫_ℂ = ⟪u,B (D u)⟫_ℂ := hB.isSymmetric _ _
  rw [inner_sub_right,← he,h,hb,hc,sub_self]

theorem Pinned.drift (h : Pinned x) :
    ⟪x,P A (C A 0 x) - C A 0 (P A x)⟫_ℂ = 0 := by
  apply commute_mean (C_sa A 0) ((kinetic_sa A).add (bare_sa A)) (h.instant hbar)
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,map_add,
    kinetic_P,bare_P]

#print axioms bare
#print axioms Pinned.growing
#print axioms Pinned.instant
#print axioms Pinned.drift

end ADM.Gowdy.VolumeKick
