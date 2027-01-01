import TorusCanonicalSwitchConditioning
/-! # One fixed projector works on an open interval of second readings -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 650000
set_option maxRecDepth 3200
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {b p x y : H}

variable {C : Chart H} {U : H ≃ₗᵢ[ℂ] H} {t : ℝ}

theorem Chart.splice_eq (h : U C.b = C.p) :
    raw C.b C.p = splice (effect C.p) U := by
  rw [← h,raw_splice]

/-- There is no need to change the projector as the second reading moves
locally. This supplies no uniform size for the open interval. -/
theorem robust {U : ℝ → H ≃ₗᵢ[ℂ] H} (hu : ∀ y, Continuous (fun r => U r y))
    (hc : Calibrated (U t) x C) :
    ∀ᶠ r in 𝓝 t, ∃ D : Chart H, D.p = C.p ∧
    raw D.b D.p = splice (effect C.p) (U r) ∧
    ‖undo D.b D.p‖ ≤ 41 ∧ 4/3 < ‖raw D.b D.p x‖^2 := by
  have ha : Continuous (fun r => ‖⟪C.p,U r C.p⟫_ℂ‖) :=
    (continuous_const.inner (hu C.p)).norm
  have hb : Continuous (fun r => ‖splice (effect C.p) (U r) x‖^2) := by
    simp only [splice_apply]
    exact (continuous_const.add ((effect C.p).continuous.comp (hu x))).norm.pow 2
  have hp : (1:ℝ)/20 < ‖⟪C.p,U t C.p⟫_ℂ‖ := by
    have h := (U t).inner_map_map C.b C.p
    rw [hc.late] at h
    rw [h]
    linarith only [hc.separation]
  have hq : 4/3 < ‖splice (effect C.p) (U t) x‖^2 := by
    rw [← Chart.splice_eq hc.late]
    linarith only [hc.inflation]
  filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hp),
    hb.continuousAt.eventually (lt_mem_nhds hq)] with r hr hgap
  let b := (U r).symm C.p
  have hbr : U r b = C.p := (U r).apply_symm_apply _
  have hi : 1/20 < ‖⟪b,C.p⟫_ℂ‖ := by
    rw [← (U r).inner_map_map b C.p,hbr]
    exact hr
  let D : Chart H := ⟨b,C.p,((U r).symm.norm_map _).trans C.hp,C.hp,
    norm_pos_iff.mp (lt_trans (by norm_num) hi)⟩
  have hs : raw D.b D.p = splice (effect C.p) (U r) :=
    Chart.splice_eq (C:=D) hbr
  refine ⟨D,rfl,hs,?_,by rw [hs];exact hgap⟩
  refine (undo_bound D.hb D.hp).trans ?_
  have hm : 2 / ‖⟪D.b,D.p⟫_ℂ‖ ≤ (2:ℝ) / (1/20) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hi.le
  linarith only [hm]

#print axioms Chart.splice_eq
#print axioms robust

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
