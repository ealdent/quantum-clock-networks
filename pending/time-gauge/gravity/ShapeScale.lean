import ShapeWitness
import TwoScalar

/-! Finite conformal changes of the underlying positive metric. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

open Half (Positive)
open scoped Topology
open Filter Set

theorem det_mul (f : R) (q : Tensor R) : det (f • q) = f^3 * det q := by
  simp only [det,Pi.smul_apply,smul_eq_mul]
  ring

theorem admissible_mul (z : Q) {f : R} (hf : Positive f) : Admissible (f • (g z).q) := by
  have ha : Admissible (g z).q := admissible z
  refine ⟨fun i j => congrArg (f * ·) (ha.1 i j),fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,map_mul]
    exact mul_pos (hf x) (ha.2.1 x)
  · have h : minor₂ (f • (g z).q) = f ^ 2 * minor₂ (g z).q := by
      simp only [minor₂,Pi.smul_apply,smul_eq_mul]; ring
    rw [h,map_mul,map_pow]
    exact mul_pos (pow_pos (hf _) _) (ha.2.2.1 x)
  · rw [det_mul,map_mul,map_pow]
    exact mul_pos (pow_pos (hf _) _) (ha.2.2.2 x)

def conformal (z : Q) {f : R} (hf : Positive f) : Q :=
  config (f • (g z).q) (phi z) (admissible_mul z hf)

theorem conformal_q (z : Q) {f : R} (hf : Positive f) :
    (g (conformal z hf)).q = f • (g z).q := rfl

theorem scale_project (z : Q) (f : R) :
    project region.flip (scale z f) = scale z f :=
  project_pack _ fun i j => congrArg (f * ·) ((g z).sq i j)

def segment (f : R) (t : ℝ) := 1 + t • (f-1)

theorem segment_pos {f : R} (hf : Positive f) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Positive (segment f t) := by
  intro x
  rw [segment,map_add,map_one,map_smul,smul_eq_mul,map_sub,map_one]
  rcases ht.1.eq_or_lt with eq | lt
  · rw [← eq,zero_mul,add_zero]; exact one_pos
  · linarith [ht.2,mul_pos lt (hf x)]

theorem scale_line (z : Q) {f : R} {t : ℝ} (h : Positive (segment f t)) :
    z.val + t • project region.flip (scale z (f-1)) = (conformal z h).val := by
  rw [scale_project]
  funext j
  rcases j with _ | ⟨i,j⟩
  · change phi z + t • (0:R) = phi z
    rw [smul_zero,add_zero]
  · change (g z).q i j + t • ((f-1) * (g z).q i j) = segment f t * (g z).q i j
    rw [segment,add_mul,one_mul,smul_mul_assoc]

theorem move_scale (z : Q) {f : R} {t : ℝ} (h : Positive (segment f t)) :
    region.move z (scale z (f-1)) t = conformal z h := by
  apply Subtype.ext
  have e := scale_line z h
  have hp : z.val + t • project region.flip (scale z (f-1)) ∈ region.carrier :=
    e.symm ▸ (conformal z h).property
  rw [Region.move,dif_pos hp]
  exact e

theorem move_end (z : Q) {f : R} (hf : Positive f) :
    region.move z (scale z (f-1)) 1 = conformal z hf := by
  have h := segment_pos hf (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  rw [move_scale z h]
  apply Subtype.ext
  change pack (segment _ _ • (g z).q, phi z) = pack (f • (g z).q, phi z)
  rw [segment,one_smul,add_sub_cancel]

theorem relative_tangent (z : Q) {f : R} {t : ℝ} (h : Positive (segment f t)) :
    ∃ b : R, scale z (f-1) = scale (conformal z h) b := by
  have hn : ∀ x, eval x (segment f t) ≠ 0 := fun x => (h x).ne'
  refine ⟨(f-1) * reciprocal (segment f t) hn,?_⟩
  rw [scale,scale,conformal_q,smul_smul,mul_assoc,mul_comm (reciprocal _ _),
    mul_reciprocal,mul_one]

#print axioms admissible_mul
#print axioms move_scale
#print axioms relative_tangent
end ADM.Quantum.ShapeTime
