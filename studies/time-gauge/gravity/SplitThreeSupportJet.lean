import SplitThreeBase
import SplitADMStencil

/-! # Surviving slots after trace differentiation -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

variable {x : Cell n} {P : Chart n Slot}

/-- A trace derivative retains a word after deleting one letter. Only
nonzero coefficients can contribute to a support certificate. -/
theorem traced_on {J L : List (Addr n Slot) → Prop}
    {v : Raw n} (hp : P.On J)
    (h : ∀ l, J l → ∀ a r, (a,r) ∈ cuts l → v a ≠ 0 → L r) :
    (traced v P).On L := by
  apply Block.on_collect
  intro i hi
  by_cases hc : P.c i = 0
  · intro j _ hne
    exact (hne (by simp [Block.scale,hc])).elim
  apply Block.On.scale
  apply on_per
  intro a r hr
  by_cases hv : v a = 0
  · rw [hv]
    exact Block.on_zero _ _
  exact Block.on_atom _ (h _ (hp i hi hc) a r hr hv)

theorem central_jet (r : ℕ) (hp : P.On (central x)) : (jetBlock r P).On (central x) := by
  apply Block.On.scale
  induction r with
  | zero => exact hp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact traced_on ih fun _ hl _ _ hr _ b hb => hl b ((cut_info hr).2.2 _ hb)

#print axioms traced_on
#print axioms central_jet
end ADM.Split.Three
