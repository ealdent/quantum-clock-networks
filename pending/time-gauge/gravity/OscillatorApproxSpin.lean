import OscillatorApproxFamily

/-! # Every transported polynomial has a uniformly approximating family -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


private theorem up_first (L l f : R) (p : P) :
    Complex.I • number l (spin L (rise f p)) =
      rise (-(sinProfile L*l) * f) (spin L p) +
        rise (cosProfile L*f) (Complex.I • number l (spin L p)) +
      Complex.I • (rise (cosProfile L*l*f) (spin L p) +
        rise (sinProfile L*f) (Complex.I • number l (spin L p))) := by
  have neg : -(sinProfile L*l) * f = -(l * (sinProfile L*f)) := by ring
  have rn (s : R) (q : P) : rise (-s) q = -rise s q := by simpa using rise_smul (-1) s q
  rw [neg,rn,show cosProfile L*l*f = l*(cosProfile L*f) by ring]
  simp only [spin_rise,map_add,number_rise,map_smul,smul_add,
    smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul]
  abel

theorem spin_family (K : Band) (t : ℝ) (p : P) :
    Nonempty (Family K (fun σ => spin (t • logR σ) p)
      (fun σ r => Complex.I • number (t • rate r σ) (spin (t • logR σ) p))) := by
  induction p using creation_induction with
  | const z =>
    simp only [spin_lit,number_lit,smul_zero]
    exact ⟨.constant _ _⟩
  | add p q ih ik =>
    obtain ⟨a⟩ := ih
    obtain ⟨b⟩ := ik
    simp only [map_add,smul_add]
    exact ⟨a.add b⟩
  | scale c p ih =>
    obtain ⟨a⟩ := ih
    apply (a.smul c).retarget
    · intro σ
      rw [map_smul]
    · intro σ r
      rw [map_smul,map_smul,smul_comm]
  | step f p ih =>
    obtain ⟨a⟩ := ih
    let b := a.up ((Coefficient.cosine K t).mul f)
    let d := a.up ((Coefficient.sine K t).mul f)
    exact (b.add (d.smul Complex.I)).retarget (fun _ => spin_rise _ _ _) (fun _ _ => up_first _ _ _ _)

theorem onCore_spin (m c : ℝ) (σ₀ σ : R) (p : P) :
    onCore m c σ₀ σ p =
      spin ((-m / c) • logR σ) (spin ((m / c) • logR σ₀) p) := by
  rw [onCore,elapsed,spin_sum]
  congr 2
  simp only [smul_neg,smul_sub,smul_smul,div_eq_mul_inv,neg_mul,neg_smul]
  abel

/-- The target first derivative is exactly the local Schrödinger vector. -/
theorem state_family (K : Band) (m c : ℝ) (σ₀ : R) (p : P) :
    Nonempty (Family K (fun σ => onCore m c σ₀ σ p)
      (fun σ r => (-Complex.I / (c:ℂ)) • generator m (rate r σ) (onCore m c σ₀ σ p))) := by
  obtain ⟨a⟩ := spin_family K (-m/c) (spin ((m/c) • logR σ₀) p)
  apply a.retarget (fun σ => onCore_spin _ _ _ _ _)
  intro σ r
  rw [onCore_spin,number_smul,generator,LinearMap.smul_apply]
  push_cast
  module

#print axioms spin_family
#print axioms onCore_spin
#print axioms state_family
end ADM.Quantum.HalfFock.Oscillator.Approx
