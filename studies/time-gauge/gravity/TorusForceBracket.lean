import TorusForceParts

/-!
# The off-shell bracket of two full shifted ADM generators

Both smearings may have spatially variable lapse and shift. All terms
are evaluated on the same positive metric and physical momentum.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter LatticeLift
open LatticeShear (generator)
open EinsteinKinetic (MatJet)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

namespace Force

theorem rate_motion (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P)
    (N : R) (X : Vec R) (M : R) (U : Vec R) :
    let W := initial z c P hp
    let b := minimal (3*c^2/16)
    let V := normalVelocity (g z) W b M
    let D := lie chart U (g z).q
    let Y := ADM.momentumRate chart X W.P
    avg (pair (momentumRate c z P hp N X) (motion z M U W.P)) =
      -normalPart (g z) W b N V - normalPart (g z) W b N D +
        avg (pair Y V) + avg (pair Y D) -
        avg (pair (correction c z (motion z N X W.P)) (motion z M U W.P)) := by
  let W := initial z c P hp
  let b := minimal (3*c^2/16)
  have e : motion z M U W.P = normalVelocity (g z) W b M + lie chart U (g z).q :=
    motion_eq z M U W (3*c^2/16)
  dsimp only
  rw [e,pair_add,map_add,rate_parts c z P hp N X (normalVelocity_sym (g z) W b M),
    rate_parts c z P hp N X (lie_sym chart U _ (g z).sq),pair_add,map_add]
  ring

/-- Recover the three independent canonical brackets in the convention
{G[N,X],G[M,U]} = dG[N,X] applied to the field of G[M,U]. -/
theorem canonical (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P)
    (N : R) (X : Vec R) (M : R) (U : Vec R) :
    let W := initial z c P hp
    let b := minimal (3*c^2/16)
    avg (pair (momentumRate c z P hp M U) (motion z N X W.P)) -
      avg (pair (momentumRate c z P hp N X) (motion z M U W.P)) =
      (g z).canonicalBracket W b integral N M +
        (g z).mixedBracket W b U integral N -
        (g z).mixedBracket W b X integral M +
        (g z).shiftBracket W integral X U := by
  let W := initial z c P hp
  let b := minimal (3*c^2/16)
  have hf : W.φ = 0 := rfl
  have hr : W.ρ = 0 := rfl
  dsimp only
  rw [rate_motion,rate_motion,correction_sym c z (motion z M U W.P) (motion z N X W.P),
    normal_normal (g z) W b hr,mixed (g z) W b hf hr,mixed (g z) W b hf hr,
    shift_shift (g z) W hf hr]
  ring

end Force

/-- Closure at arbitrary data. Neither input constraint is assumed zero. -/
theorem force_bracket (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P)
    (N : R) (X : Vec R) (M : R) (U : Vec R) :
    let W := initial z c P hp
    let b := minimal (3*c^2/16)
    avg (pair (momentumRate c z P hp M U) (motion z N X W.P)) -
      avg (pair (momentumRate c z P hp N X) (motion z M U W.P)) =
      (g z).D W integral ((g z).metricShift N M) -
        (g z).H W b integral (chart.dir U N) +
        (g z).H W b integral (chart.dir X M) +
        (g z).D W integral (chart.br X U) := by
  let W := initial z c P hp
  let b := minimal (3*c^2/16)
  have hv : LocalPotential chart W := by
    intro i
    change chart.d i 0 = (0:R) * chart.d i 0
    rw [map_zero,zero_mul]
  have h := (g z).deformation_algebra W b X integral N M hv rfl (one_mul _) U
  dsimp only
  rw [Force.canonical,h.2.2,(g z).normal_shift W b U integral N hv,
    (g z).normal_shift W b X integral M hv,h.1]
  ring

/-- Tangency to every smeared vacuum constraint at a single exact datum. -/
theorem vacuum_tangent {c : ℝ} {z : Q} {P : Tensor R} {hp : Sym P}
    (hv : LatticeExact.Vacuum c z (initial z c P hp))
    (N : R) (X : Vec R) (M : R) (U : Vec R) :
    avg (pair (momentumRate c z P hp N X) (motion z M U (initial z c P hp).P)) =
      avg (pair (momentumRate c z P hp M U) (motion z N X (initial z c P hp).P)) := by
  symm
  apply sub_eq_zero.mp
  rw [force_bracket,hv.shift,hv.normal,hv.normal,hv.shift]
  ring

#print axioms Force.canonical
#print axioms force_bracket
#print axioms vacuum_tangent
end ADM.Quantum.TorusModuli.Hamilton
