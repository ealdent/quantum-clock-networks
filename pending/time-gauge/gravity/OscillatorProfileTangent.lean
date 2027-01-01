import OscillatorProfileBase

/-! # Strong differentiability of moving creation words -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- A continuous polynomial family with a continuous filled difference quotient. -/
structure Tangent (F : ℝ → P) (p : P) : Prop where
  curve : Curve F
  expansion : ∃ D : ℝ → P, Curve D ∧ D 0 = p ∧ ∀ t, F t = F 0 + (t:ℂ) • D t

namespace Tangent
variable {F G : ℝ → P} {p q : P}

theorem constant (p : P) : Tangent (fun _ => p) 0 :=
  ⟨.constant p, fun _ => 0, .constant 0, rfl, by simp⟩

theorem add (h : Tangent F p) (k : Tangent G q) :
    Tangent (fun t => F t + G t) (p+q) := by
  obtain ⟨A,ha,hap,e⟩ := h.expansion
  obtain ⟨B,hb,hbq,d⟩ := k.expansion
  refine ⟨h.curve.add k.curve,fun t => A t + B t,ha.add hb,by simp only [hap,hbq],?_⟩
  intro t
  rw [e t,d t,smul_add]
  abel

theorem scale (a : ℂ) (h : Tangent F p) :
    Tangent (fun t => a • F t) (a • p) := by
  obtain ⟨A,ha,hap,e⟩ := h.expansion
  refine ⟨.scale continuousAt_const h.curve,fun t => a • A t,
    .scale continuousAt_const ha,by simp only [hap],?_⟩
  intro t
  rw [e t,smul_add,smul_comm]

theorem up {L : ℝ → R} {l : R} (h : Tangent F p) (hl : Variation L l) :
    Tangent (fun t => rise (L t) (F t)) (rise l (F 0) + rise (L 0) p) := by
  obtain ⟨A,ha,hap,e⟩ := h.expansion
  refine ⟨.up hl.joint h.curve,fun t => rise (secant L l t) (F t) + rise (L 0) (A t),
    .add (.up hl h.curve) (.up (Variation.fixed _) ha),by simp only [secant_zero,hap],?_⟩
  intro t
  have d : L t = L 0 + t • secant L l t := by
    by_cases ht : t = 0
    · simp [ht]
    rw [secant,if_neg ht,smul_inv_smul₀ ht,add_sub_cancel]
  rw [d,rise_add,rise_smul,smul_add]
  conv_lhs => lhs; rw [e t,map_add,map_smul]
  abel

theorem deriv (h : Tangent F p) : HasDerivAt (fun t => embed (F t)) (embed p) 0 := by
  obtain ⟨A,ha,rfl,e⟩ := h.expansion
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (tendsto_nhdsWithin_of_tendsto_nhds ha.strong.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add,e t,map_add,add_sub_cancel_left,map_smul,Complex.coe_smul,
    inv_smul_smul₀ (show t ≠ 0 from ht)]

end Tangent

#print axioms Tangent.up
#print axioms Tangent.deriv
end ADM.Quantum.HalfFock.Oscillator.Profile
