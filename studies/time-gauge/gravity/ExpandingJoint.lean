import ExpandingGeometry

/-! # A nonvacuum section satisfying the two differential equations on metric variations -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock (embed Space P)
open HalfFock.Oscillator.Profile (Positive packet onCore packet_state packet_covariant
  state_core packet_ne packet_solution rate_zero rate_eval generator_smul)
open HalfFock.Oscillator (generator)
namespace Moving

def sectionP (m c : ℝ) (U : Q → R) (z : Q) : P :=
  onCore m (rateH c) (U z) (sigma z) (1 + HalfFock.field (U z))

def vector (m c : ℝ) (U : Q → R) (z : Q) := embed (sectionP m c U z)

theorem vector_eq (m c : ℝ) (U : Q → R) (z : Q) :
    vector m c U z = packet m (rateH c) (U z) (sigma z) := by
  rw [packet_state,state_core]
  rfl

theorem rate_nonzero {c : ℝ} (hc : c ≠ 0) : rateH c ≠ 0 := by
  unfold rateH
  exact div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)

theorem nonzero (m c : ℝ) (U : Q → R) (z : Q) : vector m c U z ≠ 0 := by
  rw [vector_eq]
  exact packet_ne _ _ _ _

variable {c : ℝ} {U : Q → R} {z : Q}

theorem Reference.normal (h : Reference c U z) (hc : c ≠ 0) (m : ℝ) (N : R) :
    HasDerivAt (fun t => vector m c U (line z (ShapeTime.drift c N z) t))
      ((-Complex.I) • embed (generator m N (sectionP m c U z))) 0 := by
  have a := packet_tangent m (rateH c) (h.frozen N) (normal_clock c N z)
    (by rw [start]; exact h.positive) (positive_clock _)
  have r : HalfFock.Oscillator.Profile.rate (rateH c • (N*sigma z)) (sigma z) =
      rateH c • N := by
    apply eval_ext
    intro x
    rw [rate_eval _ (positive_clock z),map_smul,map_smul,map_mul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,mul_div_cancel_right₀ _ (positive_clock z x).ne']
  have e : HalfFock.field 0 = 0 := by
    apply HalfFock.ext
    intro v
    change (avg ((0:R)*v):ℂ) = 0
    rw [zero_mul,map_zero,Complex.ofReal_zero]
  have hn := Complex.ofReal_ne_zero.mpr (rate_nonzero hc)
  simp only [start,r,rate_zero,sub_zero,generator_smul,map_smul,smul_smul,
    div_mul_cancel₀ _ hn,e,map_zero,add_zero] at a
  simp only [vector_eq]
  exact a

theorem Reference.spatial_eq (h : Reference c U z) (m : ℝ) (X : Vec R) :
    HasDerivAt (fun t => vector m c U (line z ((tangent X).X z) t))
      ((-Complex.I) • embed (HalfFock.D X (sectionP m c U z))) 0 := by
  have a := packet_tangent m (rateH c) (h.spatial X) (spatial_clock X z)
    (by rw [start]; exact h.positive) (positive_clock _)
  have b := packet_tangent m (rateH c) (Variation.line (U z) (HalfFock.transport X (U z)))
    (Variation.line (sigma z) (HalfFock.transport X (sigma z)))
    (by simpa using h.positive) (by simpa using positive_clock z)
  have e := b.unique (packet_covariant X m (rateH c) h.positive (positive_clock z))
  simp only [zero_smul,add_zero] at e
  simp only [start] at a
  rw [e] at a
  simp only [vector_eq]
  exact a

#print axioms vector_eq
#print axioms nonzero
#print axioms Reference.normal
#print axioms Reference.spatial_eq
end Moving

end ADM.Quantum.Response
