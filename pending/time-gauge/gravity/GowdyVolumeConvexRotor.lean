import GowdyVolumeConvexKinetic
import GowdyVolumeConvexFibre
import GowdyVolumeConvexClock

/-! # Strict convexity for the moving-coordinate rotor

Three or more sites and at least three first-field labels suffice.
The result holds on both the full and cyclically invariant spaces.
Strict convexity does not require pointwise strict acceleration.
-/
noncomputable section
namespace ADM.Gowdy.VolumeConvex
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open VolumeAccel
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model E} {T V : E →L[ℂ] E}

open History VolumeFlow VolumeTrace MeasureTheory
open ArealFourier (fourier)
variable {R : ℝ} {x z : Kin E}

omit [CompleteSpace E] in
theorem nullPacket_eq_zero (hn : nullSpace T V = ⊥) (hp : NullPacket T V x) :
    x = 0 := by
  apply Lp.ext
  filter_upwards [hp,Lp.coeFn_zero E 2 (volume : Measure ℝ)] with k hk he
  rw [hn,Submodule.mem_bot] at hk
  exact hk.trans he.symm

theorem Split.action_strict_of_bot (h : Split A T V) (hn : nullSpace T V = ⊥)
    {v : E} {k : ℝ} (hk : k ≠ 0) (hv : v ≠ 0) :
    StrictConvexOn ℝ univ (VolumePhase.action A v k) :=
  h.action_strict hk (by rwa [hn,Submodule.mem_bot])

theorem Split.clock_strict_of_bot (h : Split A T V) (hn : nullSpace T V = ⊥)
    (a : ℝ) (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    (hf : First (fourier x)) (hne : x ≠ 0) :
    StrictConvexOn ℝ univ (clock A a x) :=
  h.clock_strict a hR hz hx hb hf (fun hp => hne (nullPacket_eq_zero hn hp))

omit [CompleteSpace E] in
private theorem bot_of_two_tests (hv : ∀ x, V x = 0 → V (T x) = 0 → x = 0) :
    nullSpace T V = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact hv x (nullSpace_zero hx) (nullSpace_zero (nullSpace_invariant hx))

section Rotor
open VolumeRotor VolumeMoving
open VolumeGraph (fixed)
variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
/-- Restrict the invariant kernel criterion to the cyclic fixed space. -/
def physicalNullSpace (D : VolumeGraph.Lattice N E) : Submodule ℂ (fixed D) :=
  nullSpace (physicalT D) (physicalV D)

private theorem physical_bot_of_tests (D : VolumeGraph.Lattice N E)
    (h : ∀ x, VolumeMoving.V D x = 0 → VolumeMoving.V D (VolumeMoving.T D x) = 0 → x = 0) :
    nullSpace (physicalT D) (physicalV D) = ⊥ := by
  refine bot_of_two_tests fun x hx ht => ?_
  apply Subtype.ext
  apply h x.val
  · rw [← physicalV_apply,hx]
    rfl
  · rw [← physicalT_apply,← physicalV_apply,ht]
    rfl

local notation "L" => lattice N m δ η hbar
variable (hN : 3 ≤ N) (hm : 3 ≤ m) (hd : δ ≠ 0) (hh : hbar ≠ 0)
include hN hm hd hh

theorem rotor_null : nullSpace (VolumeMoving.T L) (VolumeMoving.V L) = ⊥ :=
  bot_of_two_tests fun _ => two_tests hN hm hd hh

theorem physical_null : physicalNullSpace L = ⊥ :=
  physical_bot_of_tests L fun _ => two_tests hN hm hd hh

theorem rotor_action_strict {v : Space N m} {k : ℝ} (hk : k ≠ 0) (hv : v ≠ 0) :
    StrictConvexOn ℝ univ (VolumePhase.action (model L) v k) :=
  (modelSplit L).action_strict_of_bot (rotor_null hN hm hd hh) hk hv

theorem physical_action_strict {v : fixed L} {k : ℝ} (hk : k ≠ 0) (hv : v ≠ 0) :
    StrictConvexOn ℝ univ (VolumePhase.action (physical L) v k) :=
  (physicalSplit L).action_strict_of_bot (physical_null hN hm hd hh) hk hv

theorem rotor_clock_strict {X Z : Kin (Space N m)} (a : ℝ) (hR : 0 ≤ R)
    (hz : TimesK Z X) (hx : Band R X) (hb : Band R Z) (hf : First (fourier X)) (hne : X ≠ 0) :
    StrictConvexOn ℝ univ (clock (model L) a X) :=
  (modelSplit L).clock_strict_of_bot (rotor_null hN hm hd hh) a hR hz hx hb hf hne

theorem physical_clock_strict {X Z : Kin (fixed L)} (a : ℝ) (hR : 0 ≤ R)
    (hz : TimesK Z X) (hx : Band R X) (hb : Band R Z) (hf : First (fourier X)) (hne : X ≠ 0) :
    StrictConvexOn ℝ univ (clock (physical L) a X) :=
  (physicalSplit L).clock_strict_of_bot (physical_null hN hm hd hh) a hR hz hx hb hf hne

end Rotor

#print axioms nullPacket_eq_zero
#print axioms Split.action_strict_of_bot
#print axioms Split.clock_strict_of_bot
#print axioms physicalNullSpace
#print axioms rotor_null
#print axioms physical_null
#print axioms rotor_action_strict
#print axioms physical_action_strict
#print axioms rotor_clock_strict
#print axioms physical_clock_strict

end ADM.Gowdy.VolumeConvex
