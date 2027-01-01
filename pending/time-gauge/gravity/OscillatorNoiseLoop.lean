import OscillatorImplementation
import OscillatorNoise
import OscillatorProbe

/-! # Reference-branch protocol valid at every allowed variance -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


namespace Noise

def kick (m s : ℝ) (X : R × R) := action m s X.1 X.2

theorem kick_inv {m : ℝ} (hm : 0 < m) (s : ℝ) (X : R × R) (ψ : H) :
    kick m s X (kick m s (-X) ψ) = ψ := by
  rw [kick,kick,action_add hm,Prod.fst_neg,Prod.snd_neg,add_neg_cancel,add_neg_cancel,
    symp,B_neg,B_neg,B_symm X.1 X.2,sub_self,mul_zero,zero_div,Complex.exp_zero,one_smul,
    action_zero]

theorem commute {m : ℝ} (hm : 0 < m) (s : ℝ) (X Y : R × R) (ψ : H) :
    kick m s X (kick m s Y ψ) =
      Complex.exp (-Complex.I * symp X.1 X.2 Y.1 Y.2) • kick m s Y (kick m s X ψ) := by
  unfold kick
  rw [action_add hm,action_add hm,smul_smul,←Complex.exp_add,add_comm Y.1,add_comm Y.2,
    symp,symp,B_symm Y.1 X.2,B_symm Y.2 X.1]
  congr 2
  ring

def cycle (m s : ℝ) (X Y : R × R) (ψ : H) :=
  kick m s X (kick m s Y (kick m s (-X) (kick m s (-Y) ψ)))

theorem cycle_phase {m : ℝ} (hm : 0 < m) (s : ℝ) (X Y : R × R) (ψ : H) :
    cycle m s X Y ψ = Complex.exp (-Complex.I * symp X.1 X.2 Y.1 Y.2) • ψ := by
  rw [cycle,commute hm,kick_inv hm,kick_inv hm]

theorem cycle_invariant {m : ℝ} (hm : 0 < m) (s : ℝ) (L : R) (X Y : R × R) (ψ : H) :
    cycle m s (rotate m L X) (rotate m L Y) ψ = cycle m s X Y ψ := by
  rw [cycle_phase hm,cycle_phase hm,rotate,turn_symp hm (circle _)]

theorem universal_reading {m : ℝ} (hm : 0 < m) (s : ℝ) (X Y : R × R)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    probY ψ (cycle m s X Y ψ) = probY (embed 1) (loop m X Y (embed 1)) := by
  have he : symp X.1 X.2 Y.1 Y.2 = ((avg (X.1*Y.2) - avg (X.2*Y.1):ℝ):ℂ) := by
    rw [symp,B,B,Complex.ofReal_sub]
  rw [cycle_phase hm,loop_phase hm,he,scalar_reading hψ,scalar_reading embed_one]

/-- Arbitrary common local change of origin, arbitrary excess Gaussian noise,
and arbitrary normalized incoming vector in the enlarged representation. -/
theorem protocol {m : ℝ} (hm : 0 < m) {f : R} (hf : B f f = 1)
    (s τ : ℝ) (L : R) {ψ : H} (hψ : ‖ψ‖ = 1) :
    let start := rotate m L (A m f)
    let late := fun X => rotate m L (rotate m (τ • (1:R)) X)
    (probY ψ (cycle m s start (late (A m f)) ψ),
     probY ψ (cycle m s start (late (C m f)) ψ)) = readPair m τ := by
  dsimp only
  rw [cycle_invariant hm,cycle_invariant hm,universal_reading hm _ _ _ hψ,
    universal_reading hm _ _ _ hψ,read_loops hm hf τ embed_one]

#print axioms cycle_phase
#print axioms protocol
end Noise
end ADM.Quantum.HalfFock.Oscillator
