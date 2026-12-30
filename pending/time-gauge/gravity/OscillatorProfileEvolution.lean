import OscillatorProfileChain
import HalfUnitaryControl

/-! # Local unitary generators for arbitrarily varying lapse profiles -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


theorem number_add (L M : R) (p : P) :
    number (L + M) p = number L p + number M p := by
  induction p using creation_induction with
  | const z => simp only [number_lit,zero_add]
  | add p q ih ik => simp only [map_add,ih,ik]; abel
  | scale a p ih => simp only [map_smul,ih,smul_add]
  | step f p ih =>
    simp only [number_rise,ih,map_add,add_mul,rise_add]
    abel

theorem number_smul (c : ℝ) (L : R) (p : P) :
    number (c • L) p = (c:ℂ) • number L p := by
  induction p using creation_induction with
  | const z => simp only [number_lit,smul_zero]
  | add p q ih ik => simp only [map_add,ih,ik,smul_add]
  | scale a p ih => rw [map_smul,ih,map_smul,smul_comm]
  | step f p ih => rw [number_rise,number_rise,ih,map_smul,smul_mul_assoc,rise_smul,smul_add]

theorem generator_smul (m c : ℝ) (L : R) (p : P) :
    generator m (c • L) p = (c:ℂ) • generator m L p := by
  simp only [generator,LinearMap.smul_apply,number_smul]
  rw [smul_comm]

theorem spin_number (L M : R) (p : P) :
    spin L (number M p) = number M (spin L p) := by
  induction p using creation_induction with
  | const z => simp only [number_lit,spin_lit,map_zero]
  | add p q ih ik => simp only [map_add,ih,ik]
  | scale a p ih => simp only [map_smul,ih]
  | step f p ih =>
    simp only [number_rise,map_add,spin_rise,map_smul,ih,
      mul_left_comm (cosProfile L) M,mul_left_comm (sinProfile L) M,smul_add]
    abel

theorem spin_generator (m : ℝ) (L M : R) (p : P) :
    spin L (generator m M p) = generator m M (spin L p) := by
  simp only [generator,LinearMap.smul_apply,map_smul,spin_number]

theorem evolve_variation (m : ℝ) {L : ℝ → R} {l : R} (h : Variation L l) (p : P) :
    HasDerivAt (fun t => evolve m (L t) (embed p))
      (Complex.I • evolve m (L 0) (embed (generator m l p))) 0 := by
  simp only [evolve_embed,spin_generator]
  simpa only [number_smul,generator,LinearMap.smul_apply,map_smul] using
    (spin_tangent (h.smul m) p).deriv

theorem evolve_strong (m : ℝ) {L : ℝ → R} {l : R} (h : Variation L l) (ψ : Space) :
    ContinuousAt (fun t => evolve m (L t) ψ) 0 :=
  strong_of_tests (fun t => evolve m (L t)) (evolve m (L 0))
    (fun p => (evolve_variation m h p).continuousAt.tendsto) ψ

/-- Positive phase in the Heisenberg convention. -/
theorem evolve_line (m : ℝ) (L : R) (p : P) :
    HasDerivAt (fun t : ℝ => evolve m (t • L) (embed p))
      (Complex.I • embed (generator m L p)) 0 := by
  simpa only [zero_add,zero_smul,evolve_zero] using evolve_variation m (Variation.line 0 L) p

/-- Inverse phase in the Schrödinger convention. -/
theorem evolve_inverse_line (m : ℝ) (L : R) (p : P) :
    HasDerivAt (fun t : ℝ => evolve m (-(t • L)) (embed p))
      ((-Complex.I) • embed (generator m L p)) 0 := by
  have e : generator m (-L) p = -generator m L p := by
    simpa using generator_smul m (-1) L p
  simpa only [smul_neg,e,map_neg,neg_smul] using evolve_line m (-L) p

#print axioms spin_generator
#print axioms evolve_variation
#print axioms evolve_strong
#print axioms evolve_line
#print axioms evolve_inverse_line
end ADM.Quantum.HalfFock.Oscillator.Profile
