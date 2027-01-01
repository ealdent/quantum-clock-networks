import GowdyArealSwitchAnchor
import GowdyArealHilbertHistory

/-! # A reversible change of clock on the group-averaged gravitational Hilbert space -/
noncomputable section
namespace ADM.Gowdy.ArealSwitch
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealCovariant
open Physical (fixed)
open scoped InnerProductSpace
variable (e : Sign)

def radiationAt (l : ℝ) : Dynamics fixed where
  U a b := waves e (time l a) (time l b)
  self a := waves_self e (time l a)
  comp a b c := waves_comp e (time l a) (time l b) (time l c)
  joint := by
    have h : Continuous (fun z : ℝ × ℝ × fixed => (l,z)) :=
      continuous_const.prodMk continuous_id
    have c := (wave_joint e).comp h
    exact c

def radiation : ArealSum.Family fixed := ⟨radiationAt e,wave_joint e⟩

/-- The switched state carries log scale, log area, translation-invariant
radiation and the sign of the momentum. -/
def state (q : ℝ) (z : Universe e) :=
  switch e (radiation e) q (atLog e 0 z)

theorem state_ae (a q : ℝ) (z : Universe e) (σ : Bool) :
    ∀ᵐ l : ℝ, ⇑(state e q z σ l) =ᵐ[volume] fun b =>
      waves e (time l a) (time l b) (dial σ (atLog e a z) l (q-e.val*(b-a))) :=
  anchor e (radiation e) q a (atLog e a z) (atLog e 0 z) (slices e a 0 z) σ

theorem state_move (q r : ℝ) (z : Universe e) (σ : Bool) :
    (evolution e (radiation e)).U q r (state e q z σ) = state e r z σ :=
  switch_step e (radiation e) q r (atLog e 0 z) σ

theorem state_law (a q : ℝ) (z : Universe e) :
    areaLaw (state e q z) = (probability (atLog e a z)).map (fun u => a + e.val*(q-u)) :=
  law_anchor e (radiation e) q a (atLog e a z) (atLog e 0 z) (slices e a 0 z)

theorem state_inner (q : ℝ) (z w : Universe e) :
    ⟪state e q z true,state e q w true⟫_ℂ +
      ⟪state e q z false,state e q w false⟫_ℂ = ⟪z,w⟫_ℂ :=
  (switch_inner e (radiation e) q (atLog e 0 z) (atLog e 0 w)).trans ((atLog e 0).inner_map_map z w)

theorem state_norm (q : ℝ) (z : Universe e) :
    ‖state e q z true‖^2 + ‖state e q z false‖^2 = ‖z‖^2 := by
  exact (switch_norm e (radiation e) q (atLog e 0 z)).trans
    (congrArg (fun x : ℝ => x^2) ((atLog e 0).norm_map z))

def rejoin (q : ℝ) (y : Bool → Full) := (atLog e 0).symm (join e (radiation e) q y)

theorem rejoin_state (q : ℝ) (z : Universe e) : rejoin e q (state e q z) = z := by
  exact (congrArg (atLog e 0).symm (join_switch e (radiation e) q (atLog e 0 z))).trans
    ((atLog e 0).symm_apply_apply z)

theorem admissible_iff (q : ℝ) (y : Bool → Full) :
    allowed e (radiation e) q y ↔ ∃! z : Universe e, state e q z = y := by
  constructor
  · intro h
    refine ⟨rejoin e q y,?_,?_⟩
    · exact (congrArg (switch e (radiation e) q)
        ((atLog e 0).apply_symm_apply (join e (radiation e) q y))).trans
        (switch_join e (radiation e) q h)
    · intro z hz
      exact (rejoin_state e q z).symm.trans (congrArg (rejoin e q) hz)
  · rintro ⟨z,rfl,_⟩
    exact allowed_switch e (radiation e) q (atLog e 0 z)

#print axioms state_ae
#print axioms state_move
#print axioms state_law
#print axioms state_inner
#print axioms state_norm
#print axioms rejoin_state
#print axioms admissible_iff

end ADM.Gowdy.ArealSwitch
