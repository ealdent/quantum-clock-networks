import SliceBinaryCellEvent

/-! # An explicit binary partition with a nonprojective positive-energy readout -/
noncomputable section
namespace ADM.Slice.BinaryCell
open Set MeasureTheory Filter Pair Shift Hardy
open scoped Topology InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

/-- The negative half-line including the origin has the true tag. -/
def tag (η : ℝ) : Bool := if η ≤ 0 then true else false

theorem tag_measurable : Measurable tag :=
  Measurable.ite (p := fun η : ℝ => η ≤ 0) measurableSet_Iic measurable_const measurable_const

def P : Op H := Cell.proj tag tag_measurable true

def Q : Op Space := compress embed P

theorem gate : Gate (Iic 0) P := by
  have he : {r | tag r = true} = Iic (0:ℝ) := by ext r; simp [tag]
  rw [← he]
  exact proj_gate tag_measurable true

theorem nontrivial : P ≠ 0 ∧ P ≠ 1 := by
  rw [ne_eq,gate.zero_iff,ne_eq,gate.one_iff,compl_Iic,Real.volume_Iic,Real.volume_Ioi]
  exact ⟨ENNReal.top_ne_zero,ENNReal.top_ne_zero⟩

theorem false_eq : Cell.proj tag tag_measurable false = 1 - P := by
  apply eq_sub_iff_add_eq.mpr
  have h := Cell.sum_proj tag tag_measurable
  rw [Fintype.sum_bool] at h
  exact (add_comm _ _).trans h

theorem true_compress : compress embed (Cell.proj tag tag_measurable true) = Q := rfl

theorem false_compress : compress embed (Cell.proj tag tag_measurable false) = 1 - Q := by
  rw [false_eq,map_sub,compress_id]
  rfl

theorem Q_self : IsSelfAdjoint Q := compress_selfAdjoint embed gate.self

theorem Q_bounds (x : Space) : (⟪x,Q x⟫_ℂ).re ∈ Icc (0:ℝ) (‖x‖^2) :=
  Cell.effect_bounds tag tag_measurable true x

theorem Q_unsharp : Q - Q * Q ≠ 0 := gate.unsharp nontrivial.1 nontrivial.2

theorem overlap :
    compress embed (Cell.proj tag tag_measurable true) *
      compress embed (Cell.proj tag tag_measurable false) ≠ 0 := by
  rw [false_compress,true_compress,mul_sub,mul_one]
  exact Q_unsharp

theorem witness :
    ∃ x : ↥(GroupLaw.domain Hardy.flow), ‖x.val‖ = 1 ∧
      ‖Q x.val‖^2 < (⟪x.val,Q x.val⟫_ℂ).re :=
  gate.witness nontrivial.1 nontrivial.2

theorem Q_moving :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ s in 𝓝[>] (0:ℝ),
      c*s ≤ ‖Q * (Hardy.flow (-s) * Q * Hardy.flow s) -
        (Hardy.flow (-s) * Q * Hardy.flow s) * Q‖ := by
  simpa only [move,sandwich,Q] using gate.moving nontrivial.1 nontrivial.2

#print axioms gate
#print axioms false_compress
#print axioms Q_unsharp
#print axioms overlap
#print axioms witness
#print axioms Q_moving
end ADM.Slice.BinaryCell
