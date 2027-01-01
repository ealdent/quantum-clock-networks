import HalfDomain
import WeightTrace

/-! # Choosing a pointwise homogeneous representative for every low label -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 980000

theorem eigen_pure {a : L} {d : ℝ} (h : Eigen a d) (hd : d ≠ 0) :
    ∃ b : L, Pure b d ∧ atom a = atom b := by
  have k : Pure (γ 1 metric.v a) (3/2 + d - 3/2) := by
    intro f
    rw [gamma_freeze]
    exact pure_volume.toEigen.contract f h
  refine ⟨region.constant (constR R (-4/d)) * γ 1 metric.v a,?_,?_⟩
  · simpa only [zero_add,add_sub_cancel_left] using (pure_const (constR R (-4/d))).mul k
  · apply Subtype.ext
    funext z
    have e := trace_pair (ofLabel a)
    unfold Eigen at h
    rw [volume,pairAt_label,h,smul_smul] at e
    have he : region.calculus.value z (γ 1 metric.v a) =
        (-1/4:ℝ)*d*region.calculus.value z a := congrFun (congrArg Subtype.val e) z
    rw [atom_apply,atom_apply]
    congr 1
    change _ = avg (region.read z _)
    rw [map_mul,Region.read_const]
    change _ = integral.avg (constR R _ * _)
    rw [average_const]
    change _ = (-4/d) * region.calculus.value z (γ 1 metric.v a)
    rw [he]
    field_simp

theorem Low.pure {a : L} (h : Low a) :
    ∃ (b : L) (d : ℝ), Pure b d ∧ d < 0 ∧ atom a = atom b := by
  obtain ⟨d,hd,e⟩ := h
  obtain ⟨b,k,r⟩ := eigen_pure e hd.ne
  exact ⟨b,d,k,hd,r⟩

#print axioms eigen_pure
#print axioms Low.pure
end ADM.Quantum.Half
