import OscillatorSpin

/-! # Local commuting unitaries on the whole space -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


open Axis

theorem rise_zero (p : P) : rise 0 p = 0 := by
  simpa using rise_smul 0 0 p

theorem rise_sub (f g : R) (p : P) : rise (f-g) p = rise f p - rise g p := by
  rw [sub_eq_add_neg,rise_add,sub_eq_add_neg]
  have e : rise (-g) p = -rise g p := by simpa using rise_smul (-1) g p
  rw [e]

theorem spin_zero (p : P) : spin 0 p = p := by
  have h : cosProfile 0 = 1 := eval_ext fun x => by rw [cos_eval,map_zero,Real.cos_zero,map_one]
  have g : sinProfile 0 = 0 := eval_ext fun x => by rw [sin_eval,map_zero,Real.sin_zero]
  induction p using creation_induction with
  | const z => exact spin_lit 0 z
  | add p q ih ik => rw [map_add,ih,ik]
  | scale a p ih => rw [map_smul,ih]
  | step f p ih => rw [spin_rise,ih,h,g,one_mul,zero_mul,rise_zero,smul_zero,add_zero]

theorem spin_sum (L M : R) (p : P) : spin L (spin M p) = spin (L+M) p := by
  induction p using creation_induction with
  | const z => simp only [spin_lit]
  | add p q ih ik => simp only [map_add,ih,ik]
  | scale a p ih => simp only [map_smul,ih]
  | step f p ih =>
    simp only [spin_rise,map_add,map_smul,ih,cos_sum,sin_sum,add_mul,sub_mul,rise_add,
      rise_sub,mul_assoc,smul_add,smul_smul Complex.I Complex.I,Complex.I_mul_I]
    module

def localOrbit : Orbit where
  act L := embed.comp (spin L)
  start p := by rw [LinearMap.comp_apply,spin_zero]
  cross L M p q := by
    simp only [LinearMap.comp_apply,embed_inner]
    rw [←spin_form L p (spin (M-L) q),spin_sum,add_sub_cancel]

def evolve (m : ℝ) (L : R) := localOrbit.unitary (m • L)

theorem evolve_embed (m : ℝ) (L : R) (p : P) :
    evolve m L (embed p) = embed (spin (m • L) p) :=
  localOrbit.unitary_embed _ _

theorem evolve_zero (m : ℝ) (ψ : Space) : evolve m 0 ψ = ψ := by
  rw [evolve,smul_zero,Orbit.zero]

theorem evolve_vacuum (m : ℝ) (L : R) : evolve m L (embed 1) = embed 1 := by
  rw [evolve_embed,show spin (m • L) 1 = 1 from spin_lit _ 1]

theorem evolve_add (m : ℝ) (L M : R) (ψ : Space) :
    evolve m L (evolve m M ψ) = evolve m (L+M) ψ := by
  simp only [evolve,Orbit.add,smul_add]

theorem evolve_move (m : ℝ) (L : R) (ψ ϕ : Space) :
    ⟪evolve m L ψ,ϕ⟫_ℂ = ⟪ψ,evolve m (-L) ϕ⟫_ℂ := by
  simp only [evolve,Orbit.move,smul_neg]

theorem spin_position {m : ℝ} (hm : 0 < m) (L f : R) (p : P) :
    spin L (position m f p) =
      position m (cosProfile L*f) (spin L p) +
      (m:ℂ)⁻¹ • momentum m (sinProfile L*f) (spin L p) := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [position,momentum,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    map_smul,map_add,spin_rise,spin_down]
  rw [smul_smul (m:ℂ)⁻¹,←mul_assoc,mul_comm Complex.I (m:ℂ),inv_mul_cancel_left₀ hn]
  module

theorem spin_momentum (m : ℝ) (L f : R) (p : P) :
    spin L (momentum m f p) =
      momentum m (cosProfile L*f) (spin L p) -
      (m:ℂ) • position m (sinProfile L*f) (spin L p) := by
  simp only [position,momentum,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    map_smul,map_sub,spin_rise,spin_down]
  rw [mul_assoc Complex.I,mul_comm Complex.I,←smul_smul _ Complex.I]
  simp only [smul_sub,smul_add,smul_smul Complex.I Complex.I,Complex.I_mul_I]
  module

#print axioms spin_sum
#print axioms evolve_embed
#print axioms evolve_add
#print axioms spin_position
#print axioms spin_momentum
end ADM.Quantum.HalfFock.Oscillator
