import OscillatorRotate

/-! # Two relative clock phases as actual unitary loops -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


def pulse (m : ℝ) (X : R × R) : Unitary := W m X.1 X.2

theorem pulse_inv (m : ℝ) (X : R × R) (ψ : Space) :
    pulse m X (pulse m (-X) ψ) = ψ := by
  rw [pulse,pulse,W_apply,W_apply,Prod.fst_neg,Prod.snd_neg,smul_neg,smul_neg]
  simpa only [neg_neg] using mixed_inv (-(amp m • X.1)) (-((2*m*amp m) • X.2)) ψ

theorem exchange {m : ℝ} (hm : 0 < m) (X Y : R × R) (ψ : Space) :
    pulse m X (pulse m Y ψ) =
      Complex.exp (-Complex.I * symp X.1 X.2 Y.1 Y.2) • pulse m Y (pulse m X ψ) := by
  unfold pulse
  rw [W_add hm,W_add hm,smul_smul,←Complex.exp_add,add_comm Y.1,add_comm Y.2,
    symp,symp,B_symm Y.1 X.2,B_symm Y.2 X.1]
  congr 2
  ring

def loop (m : ℝ) (X Y : R × R) (ψ : Space) :=
  pulse m X (pulse m Y (pulse m (-X) (pulse m (-Y) ψ)))

theorem loop_phase {m : ℝ} (hm : 0 < m) (X Y : R × R) (ψ : Space) :
    loop m X Y ψ = Complex.exp (-Complex.I * symp X.1 X.2 Y.1 Y.2) • ψ := by
  rw [loop,exchange hm,pulse_inv,pulse_inv]

theorem loop_invariant {m : ℝ} (hm : 0 < m) (L : R) (X Y : R × R) (ψ : Space) :
    loop m (rotate m L X) (rotate m L Y) ψ = loop m X Y ψ := by
  rw [loop_phase hm,loop_phase hm,rotate,turn_symp hm (circle _)]

def A (m : ℝ) (f : R) : R × R := (Real.sqrt m • f,0)
def C (m : ℝ) (f : R) : R × R := (0,(Real.sqrt m)⁻¹ • f)

theorem turn_uniform (m τ : ℝ) (X : R × R) :
    rotate m (τ • (1:R)) X =
      (Real.cos (m*τ) • X.1 - m • (Real.sin (m*τ) • X.2),
       Real.cos (m*τ) • X.2 + m⁻¹ • (Real.sin (m*τ) • X.1)) := by
  apply Prod.ext <;> apply eval_ext <;> intro x <;>
    simp only [rotate,turn,map_mul,map_add,map_sub,cos_eval,sin_eval,map_smul,smul_eq_mul,
      map_one,mul_one]

theorem phase_sin {m : ℝ} (hm : 0 < m) {f : R} (hf : B f f = 1)
    (τ : ℝ) (ψ : Space) :
    loop m (A m f) (rotate m (τ • (1:R)) (A m f)) ψ =
      Complex.exp (-Complex.I * Real.sin (m*τ)) • ψ := by
  rw [loop_phase hm,turn_uniform]
  simp only [symp,A,B_zero_left,B_smul_left,B_add,B_smul,B_zero,hf,mul_zero,zero_add,
    mul_one,sub_zero]
  congr 3
  rw [Complex.ofReal_inv]
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : (Real.sqrt m:ℂ)^2 = m := by exact_mod_cast Real.sq_sqrt hm.le
  field_simp [hmC]
  linear_combination (Real.sin (m*τ):ℂ) * h

theorem phase_cos {m : ℝ} (hm : 0 < m) {f : R} (hf : B f f = 1)
    (τ : ℝ) (ψ : Space) :
    loop m (A m f) (rotate m (τ • (1:R)) (C m f)) ψ =
      Complex.exp (-Complex.I * Real.cos (m*τ)) • ψ := by
  rw [loop_phase hm,turn_uniform]
  simp only [symp,A,C,B_zero_left,B_smul_left,B_add,B_smul,B_zero,hf,mul_zero,add_zero,
    mul_one,sub_zero]
  congr 3
  rw [Complex.ofReal_inv]
  have hp : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hpC : (Real.sqrt m:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hpC]

#print axioms loop_phase
#print axioms loop_invariant
#print axioms phase_sin
#print axioms phase_cos
end ADM.Quantum.HalfFock.Oscillator
