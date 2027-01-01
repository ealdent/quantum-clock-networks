import GowdyArealCurveSecant
import GowdyArealCurveQuadratic

/-! # The actual tangent cone of the Gowdy zero-momentum level

At a regular datum all linearized directions integrate. At a stationary
datum the velocity must itself have zero momentum. In either case the
full curve can be chosen quadratic in time and smooth in both variables.
-/
noncomputable section
namespace ADM.Gowdy.ArealCurve
open Cauchy Real Filter Set ArealCharge
open scoped ContDiff Topology ENat
set_option maxHeartbeats 780000
set_option maxRecDepth 2400

variable {d v e : Data}

theorem realizable_of_quadratic (hv : Smooth v) (he : Smooth e)
    (h : ∀ t : ℝ, (line d (line v e t) t).momentum = 0) : Realizable d v :=
  ⟨line v e, secant_line hv he, Eventually.of_forall h⟩

theorem quadratic_of_tangent (hd : Smooth d) (hz : d.momentum = 0)
    (hv : Tangent d v) (hc : generator d hd = zero → v.momentum = 0) :
    ∃ a : Data, Smooth a ∧ ∀ t : ℝ, (line d (line v a t) t).momentum = 0 := by
  by_cases hg : generator d hd = zero
  · refine ⟨zero, smooth_zero, fun t => ?_⟩
    have h0 : line v zero t = v := by
      apply Data.ext <;> intro x <;> simp [line, zero]
    rw [h0, zero_level_line hz hv, hc hg, mul_zero]
  exact regular_quadratic hd hz hg hv

theorem realizable_iff (hd : Smooth d) (hz : d.momentum = 0) :
    Realizable d v ↔ Tangent d v ∧ (generator d hd = zero → v.momentum = 0) := by
  refine ⟨fun h => ⟨h.tangent, h.stationary_zero hd hz⟩, ?_⟩
  rintro ⟨hv, hc⟩
  obtain ⟨a, ha, he⟩ := quadratic_of_tangent hd hz hv hc
  exact realizable_of_quadratic hv.1 ha he

theorem regular_iff (hd : Smooth d) (hz : d.momentum = 0)
    (hg : generator d hd ≠ zero) : Realizable d v ↔ Tangent d v := by
  simp [realizable_iff hd hz, hg]

theorem stationary_iff (hd : Smooth d) (hz : d.momentum = 0)
    (hg : generator d hd = zero) : Realizable d v ↔ Smooth v ∧ v.momentum = 0 := by
  rw [realizable_iff hd hz, (stationary hd hg v).1]
  simp [hg]

theorem quadratic_iff (hd : Smooth d) (hz : d.momentum = 0) :
    Realizable d v ↔ Smooth v ∧
      ∃ a : Data, Smooth a ∧ ∀ t : ℝ, (line d (line v a t) t).momentum = 0 := by
  constructor
  · intro h
    exact ⟨h.tangent.1, quadratic_of_tangent hd hz h.tangent (h.stationary_zero hd hz)⟩
  rintro ⟨hv, a, ha, he⟩
  exact realizable_of_quadratic hv ha he

/-- A global jointly smooth representative with the given pointwise velocity. -/
theorem Realizable.curve (h : Realizable d v) (hd : Smooth d) (hz : d.momentum = 0) :
    ∃ γ : ℝ → Data, γ 0 = d ∧ (∀ t, Smooth (γ t)) ∧ (∀ t, (γ t).momentum = 0) ∧
      ContDiff ℝ ∞ (fun z : ℝ × ℝ => (γ z.1).g z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × ℝ => (γ z.1).p z.2) ∧
      ∀ x, HasDerivAt (fun t => (γ t).g x) (v.g x) 0 ∧
        HasDerivAt (fun t => (γ t).p x) (v.p x) 0 := by
  obtain ⟨hv, a, ha, he⟩ := (quadratic_iff hd hz).mp h
  refine ⟨fun t => line d (line v a t) t, line_at_zero d _,
    fun t => hd.affine (hv.affine ha t) t, he, ?_, ?_, (secant_line hv ha).deriv d⟩
  · exact (hd.g.comp contDiff_snd).add (contDiff_fst.mul
      ((hv.g.comp contDiff_snd).add (contDiff_fst.mul (ha.g.comp contDiff_snd))))
  exact (hd.p.comp contDiff_snd).add (contDiff_fst.mul
    ((hv.p.comp contDiff_snd).add (contDiff_fst.mul (ha.p.comp contDiff_snd))))

#print axioms realizable_of_quadratic
#print axioms quadratic_of_tangent
#print axioms realizable_iff
#print axioms regular_iff
#print axioms stationary_iff
#print axioms quadratic_iff
#print axioms Realizable.curve

end ADM.Gowdy.ArealCurve
