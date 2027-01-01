import GowdyArealSwitchView
import GowdyArealCovariantLaw

/-! # Exactly which pairs of quantum-clock slices represent a physical state -/
noncomputable section
namespace ADM.Gowdy.ArealSwitch
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealCovariant
open ArealReadout (position)
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (e : Sign) (F : ArealSum.Family E)

/-- Clock reduction at a fixed reading q, initially in the slice b=0. -/
def switch (q : ℝ) (x : Packet E) (σ : Bool) := view e F q (dial σ x)

def spectral (q : ℝ) (y : Packet E) :=
  position.symm ((view e F q).symm y)

def allowed (q : ℝ) (y : Bool → Packet E) :=
  ∀ σ, PositiveBand (spectral e F q (y σ))

def join (q : ℝ) (y : Bool → Packet E) :=
  restore true (spectral e F q (y true)) + restore false (spectral e F q (y false))

theorem spectral_switch (q : ℝ) (x : Packet E) (σ : Bool) :
    spectral e F q (switch e F q x σ) = channel σ x := by
  rw [switch,spectral,LinearIsometryEquiv.symm_apply_apply]
  exact position.symm_apply_apply _

theorem allowed_switch (q : ℝ) (x : Packet E) : allowed e F q (switch e F q x) := by
  intro σ
  rw [spectral_switch]
  exact channel_positive _ _

theorem join_switch (q : ℝ) (x : Packet E) : join e F q (switch e F q x) = x := by
  rw [join,spectral_switch,spectral_switch]
  exact ArealCovariant.reconstruct x

theorem switch_join (q : ℝ) {y : Bool → Packet E} (h : allowed e F q y) :
    switch e F q (join e F q y) = y := by
  funext σ
  have hv := represent (y := fun τ => spectral e F q (y τ)) h σ
  change view e F q (position (channel σ _)) = _
  rw [join,hv,spectral,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem switch_inner (q : ℝ) (x y : Packet E) :
    ⟪switch e F q x true,switch e F q y true⟫_ℂ +
      ⟪switch e F q x false,switch e F q y false⟫_ℂ = ⟪x,y⟫_ℂ := by
  unfold switch
  rw [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,dial_inner]

theorem switch_norm (q : ℝ) (x : Packet E) :
    ‖switch e F q x true‖^2 + ‖switch e F q x false‖^2 = ‖x‖^2 := by
  unfold switch
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,dial_norm]

theorem switch_step (q r : ℝ) (x : Packet E) (σ : Bool) :
    (evolution e F).U q r (switch e F q x σ) = switch e F r x σ :=
  move e F q r (dial σ x)

#print axioms spectral_switch
#print axioms allowed_switch
#print axioms join_switch
#print axioms switch_join
#print axioms switch_inner
#print axioms switch_norm
#print axioms switch_step

end ADM.Gowdy.ArealSwitch
