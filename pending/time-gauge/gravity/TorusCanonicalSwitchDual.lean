import TorusCanonicalSwitchInverse
/-! # Unchanged branch data with the dual inner product -/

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

/-- A valid, possibly skew pair of readings. The late ray p is pulled back to
b on the first slice. Transversality is the only extra condition. -/
structure Chart (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  b : H
  p : H
  hb : ‖b‖ = 1
  hp : ‖p‖ = 1
  transverse : ⟪b,p⟫_ℂ ≠ 0

variable (C D F : Chart H)

def Chart.change : H →L[ℂ] H := raw D.b D.p * undo C.b C.p

theorem Chart.change_apply (x : H) :
    C.change D (raw C.b C.p x) = raw D.b D.p x := by
  change raw D.b D.p (undo C.b C.p (raw C.b C.p x)) = _
  rw [undo_raw C.hp C.transverse]

theorem Chart.change_self : C.change C = 1 := by
  ext x
  exact raw_undo C.hp C.transverse x

theorem Chart.change_comp : D.change F * C.change D = C.change F := by
  ext x
  change raw F.b F.p (undo D.b D.p (raw D.b D.p (undo C.b C.p x))) = _
  rw [undo_raw D.hp D.transverse]
  rfl

/-- The transformed operator acts on the skew coordinates themselves. -/
def Chart.move (B : H →L[ℂ] H) : H →L[ℂ] H := raw C.b C.p * B * undo C.b C.p

theorem Chart.move_apply (B : H →L[ℂ] H) (x : H) :
    C.move B (raw C.b C.p x) = raw C.b C.p (B x) := by
  change raw C.b C.p (B (undo C.b C.p (raw C.b C.p x))) = _
  rw [undo_raw C.hp C.transverse]

theorem Chart.move_mul (A B : H →L[ℂ] H) : C.move (A*B) = C.move A * C.move B := by
  ext x
  obtain ⟨y,rfl⟩ := ((reversible_iff C.hp C.b).mpr C.transverse).2 x
  change C.move (A*B) _ = C.move A (C.move B _)
  rw [C.move_apply,C.move_apply,C.move_apply]
  rfl

variable [CompleteSpace H]

def Chart.metric : H →L[ℂ] H := star (undo C.b C.p) * undo C.b C.p

theorem Chart.dual (x y : H) :
    ⟪x,C.metric y⟫_ℂ = ⟪undo C.b C.p x,undo C.b C.p y⟫_ℂ := by
  change ⟪x,star (undo C.b C.p) (undo C.b C.p y)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem Chart.metric_self : IsSelfAdjoint C.metric := by
  unfold IsSelfAdjoint metric
  rw [star_mul,star_star]

theorem Chart.positive {x : H} (hx : x ≠ 0) :
    0 < (⟪x,C.metric x⟫_ℂ).re := by
  have hy : undo C.b C.p x ≠ 0 := by
    intro he
    apply hx
    rw [← raw_undo C.hp C.transverse x,he,map_zero]
  rw [C.dual]
  change 0 < RCLike.re ⟪undo C.b C.p x,undo C.b C.p x⟫_ℂ
  rw [inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hy)

theorem Chart.isometric (x y : H) :
    ⟪raw C.b C.p x,C.metric (raw C.b C.p y)⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [C.dual,undo_raw C.hp C.transverse,undo_raw C.hp C.transverse]

theorem Chart.change_inner (x y : H) :
    ⟪C.change D x,D.metric (C.change D y)⟫_ℂ = ⟪x,C.metric y⟫_ℂ := by
  exact (D.isometric (undo C.b C.p x) (undo C.b C.p y)).trans (C.dual x y).symm

theorem Chart.matrix (B : H →L[ℂ] H) (x y : H) :
    ⟪raw C.b C.p x,C.metric (C.move B (raw C.b C.p y))⟫_ℂ = ⟪x,B y⟫_ℂ := by
  rw [C.move_apply,C.isometric]

theorem Chart.metric_bound : ‖C.metric‖ ≤ (1 + 2 / ‖⟪C.b,C.p⟫_ℂ‖)^2 := by
  refine (norm_mul_le _ _).trans ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (undo_bound C.hb C.hp) 2

#print axioms Chart.change_apply
#print axioms Chart.change_self
#print axioms Chart.change_comp
#print axioms Chart.move_apply
#print axioms Chart.move_mul
#print axioms Chart.dual
#print axioms Chart.metric_self
#print axioms Chart.positive
#print axioms Chart.isometric
#print axioms Chart.change_inner
#print axioms Chart.matrix
#print axioms Chart.metric_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
