import SliceSignedOperatorBase
import SliceSignedMoment

/-! # Weighted Cauchy inequality for a compact mean -/
noncomputable section
namespace ADM.Slice.Signed.Band
open Filter Set
open Endpoint (Mean q halfSq)
open scoped Topology
set_option maxHeartbeats 1100000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]

theorem cauchy (m : Mean Ω) {X Y Z : C(Ω,ℝ)} (hx : ∀ ξ, 0 < X ξ)
    (hy : ∀ ξ, (Y ξ)^2 ≤ X ξ * Z ξ) :
    (m.avg Y)^2 ≤ m.avg X * m.avg Z := by
  obtain ⟨ξ,hξ⟩ := m.nonempty
  have hp := m.strict (fun η => (hx η).le) hξ (hx ξ)
  have hn := m.pos (((m.avg X)^2) • Z + ((m.avg Y)^2) • X -
      (2*m.avg X*m.avg Y) • Y) (by
    intro η
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
      smul_eq_mul]
    apply nonneg_of_mul_nonneg_right _ (hx η)
    nlinarith only [sq_nonneg (m.avg X * Y η - m.avg Y * X η),
      mul_le_mul_of_nonneg_left (hy η) (sq_nonneg (m.avg X))])
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at hn
  exact le_of_mul_le_mul_left (by nlinarith only [hn]) hp

theorem mean_sq (m : Mean Ω) (Y : C(Ω,ℝ)) : (m.avg Y)^2 ≤ m.avg (Y^2) := by
  simpa only [m.one,one_mul] using cauchy (X:=1) (Y:=Y) (Z:=Y^2) m
    (fun _ => zero_lt_one) (fun _ => by simp)

theorem constant_of_eq (m : Mean Ω) {Y : C(Ω,ℝ)} (he : (m.avg Y)^2 = m.avg (Y^2))
    {ξ : Ω} (hξ : ξ ∈ m.support) : Y ξ = m.avg Y := by
  have hn : m.avg (Y^2 - (2*m.avg Y) • Y + ContinuousMap.const Ω ((m.avg Y)^2)) = 0 := by
    rw [map_add,map_sub,map_smul,smul_eq_mul,m.const,← he]
    ring
  have hz := m.on_support (f:=Y^2 - (2*m.avg Y) • Y + ContinuousMap.const Ω ((m.avg Y)^2))
    (by
      intro η
      simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,ContinuousMap.smul_apply,
        ContinuousMap.sub_apply,ContinuousMap.pow_apply,smul_eq_mul]
      nlinarith only [sq_nonneg (Y η - m.avg Y)]) hn hξ
  simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,ContinuousMap.pow_apply,smul_eq_mul] at hz
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hz]))

#print axioms cauchy
#print axioms mean_sq
#print axioms constant_of_eq
end ADM.Slice.Signed.Band
