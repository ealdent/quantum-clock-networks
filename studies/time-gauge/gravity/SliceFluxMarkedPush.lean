import SliceFluxMarkedMarks

/-! # The lapse is a scalar and the shift a vector at moving marks -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

/-- Both fixed marked profiles are pushed by the same map.
The equalities hold as actual functions at every sufficiently small parameter. -/
structure Push (D : ℝ → Vec R) (N : R) (Y : Vec R)
    (J : ℝ → R) (Z : ℝ → Vec R) : Prop where
  lapseRegular : Regular J
  shiftRegular : ∀ i, Regular (fun s => Z s i)
  scalar : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x, eval (mark (D s) x) (J s) = eval x N
  vector : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x,
    valueAt (Z s) (mark (D s) x) = fderiv ℝ (mark (D s)) x (valueAt Y x)

variable {W W' M N : R} {X Y V : Vec R} {U A J : ℝ → R} {D Z : ℝ → Vec R}

theorem Push.lapse (p : Push D N Y J Z) (q : MarkMotion V D) : J 0 = N := by
  apply eval_ext
  intro x
  simpa only [q.start,mark_zero] using p.scalar.self_of_nhds x

theorem Push.shift (p : Push D N Y J Z) (q : MarkMotion V D) : Z 0 = Y := by
  funext i
  apply eval_ext
  intro x
  have he := congrFun (p.vector.self_of_nhds x) i
  rw [mark_jacobian,q.start,mark_zero] at he
  simpa only [valueAt,Pi.zero_apply,adv,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
    using he

theorem Push.lapseJet (p : Push D N Y J Z) (q : MarkMotion V D) :
    JetVariation J (-(adv V N)) := by
  apply (fixed_iff q.tracks p.lapseRegular (p.lapse q)).mp
  intro x
  exact (hasDerivAt_const (0:ℝ) (eval x N)).congr_of_eventuallyEq
    (p.scalar.mono fun _ hs => hs x)

theorem Push.shiftJet (p : Push D N Y J Z) (q : MarkMotion V D) (i : I) :
    JetVariation (fun s => Z s i) (flowBracket Y V i) := by
  obtain ⟨g,hg⟩ := exists_jetVariation_of_contDiffAt (fun s => Z s i) (p.shiftRegular i)
  have he : g + adv V (Y i) = adv Y (V i) := by
    apply eval_ext
    intro x
    have hp := material_deriv hg.base (q.tracks.start x) (q.tracks.tangent x)
    rw [p.shift q] at hp
    exact hp.unique ((q.jacobian Y x i).congr_of_eventuallyEq
      (p.vector.mono fun _ hs => congrFun (hs x) i))
  have e : g = flowBracket Y V i := eq_sub_of_add_eq he
  exact e ▸ hg

theorem Push.tangent (p : Push D N Y J Z) (q : MarkMotion (velocity T W M X) D)
    (hu : U 0 = T) (ha : A 0 = W)
    (du : JetVariation U (b T W M)) (da : JetVariation A (W' * b T W M)) :
    MarkedTangent T W W' M N X Y U A J Z :=
  ⟨hu,ha,p.lapse q,p.shift q,du,da,p.lapseJet q,p.shiftJet q⟩

#print axioms Push.lapseJet
#print axioms Push.shiftJet
#print axioms Push.tangent
end ADM.Slice.GraphFlux.ProperNormal
