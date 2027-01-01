import GowdyBeamChargeLimit

/-! # Exact charge support and momentum cancellation even in an evolved squeezed basis -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
variable {B : Prescription} {i n : ℕ}

theorem unoccupied (r : ℝ) (t : Time) (h0 : i ≠ 0) (hn : i ≠ n+1) :
    Charges.Has i 0 (flying n r t) := by
  intro δ
  have h : Operator.turn (Charges.angle i δ) (data n r) = data n r := by
    apply Subtype.ext
    funext j
    by_cases he : j = i
    · subst j
      simp only [Operator.turn,data,modePair,if_neg h0,if_neg hn,rot_origin]
    simp [Operator.turn,Charges.angle,he,Label.rot]
  rw [zero_mul,phase_zero,one_smul,flying,evolve_val,evolution_rotate]
  congr 1
  rw [prepared]
  split_ifs
  · exact rotate_vacuum _
  rw [Submodule.coe_smul_of_tower,map_smul,projection,←avg_turn,input,rotate_gen,h]

theorem supported (H : Strict B) (n : ℕ) (r : ℝ) (t : Time) (z : Balanced)
    (hz : ⟪H.eigenbasis z,flying n r t⟫_ℂ ≠ 0) (i : ℕ) (h0 : i ≠ 0) (hn : i ≠ n+1) :
    chargeAt i z = 0 :=
  Charges.compatible (Charges.basis_charge H z i) (unoccupied r t h0 hn) hz

theorem total_zero (z : Balanced) : ∑ i ∈ z.val.support, signed i z = 0 := by
  have h := z.property
  unfold Occupation.momentum at h
  simp only [signed,chargeAt,neg_mul,mul_comm (freq _),neg_div,
    Finset.sum_neg_distrib,← Finset.sum_div,h,zero_div,neg_zero]

theorem outside (z : Balanced) (i : ℕ) (hi : i ∉ z.val.support) :
    signed i z = 0 := by
  simp [signed,chargeAt,Finsupp.notMem_support_iff.mp hi,Circular.charge]

theorem exact_opposition (H : Strict B) (n : ℕ) (r : ℝ) (t : Time) (z : Balanced)
    (hz : ⟪H.eigenbasis z,flying n r t⟫_ℂ ≠ 0) :
    signed 0 z + signed (n+1) z = 0 := by
  let S : Finset ℕ := {0,n+1}
  have h : (∑ i ∈ S, signed i z) = ∑ i ∈ z.val.support ∪ S, signed i z := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    rw [signed,supported H n r t z hz i hi.1 hi.2,mul_zero,zero_div]
  have e : (∑ i ∈ z.val.support, signed i z) = ∑ i ∈ z.val.support ∪ S, signed i z :=
    Finset.sum_subset Finset.subset_union_left (fun i _ hi => outside z i hi)
  rw [←e,total_zero] at h
  simpa [S] using h

#print axioms supported
#print axioms exact_opposition

end ADM.Gowdy.Beam
