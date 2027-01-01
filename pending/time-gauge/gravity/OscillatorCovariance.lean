import OscillatorCore

/-! # Commutators with spatial transport and arbitrary smooth ordinary lapse -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


open Axis

theorem rise_add (f g : R) (p : P) : rise (f+g) p = rise f p + rise g p := by
  simp only [rise_apply,field_add,add_mul,d_add]
  abel

theorem rise_smul (t : ℝ) (f : R) (p : P) :
    rise (t • f) p = (t:ℂ) • rise f p := by
  rw [rise_apply,field_smul,d_smul,rise_apply,smul_mul_assoc,smul_sub]

theorem transport_mul (X : Vec R) (L f : R) :
    transport X (L*f) = chart.dir X L * f + L*transport X f := by
  apply eval_ext
  intro x
  simp only [transport,Electric.Chart.dir_mul,map_add,map_mul,map_smul,smul_eq_mul]
  ring

theorem D_rise (X : Vec R) (f : R) (p : P) :
    D X (rise f p) = rise f (D X p) + Complex.I • rise (transport X f) p := by
  rw [rise_apply,map_sub,D_mul,D_field,smul_mul_assoc,rise_apply,rise_apply,
    d_D,smul_sub]
  abel

theorem D_position (X : Vec R) (m : ℝ) (f : R) (p : P) :
    D X (position m f p) - position m f (D X p) =
      Complex.I • position m (transport X f) p := by
  rw [position_apply,position_apply,position_apply,map_smul,D_mul,D_field,smul_mul_assoc]
  module

theorem D_momentum (X : Vec R) (m : ℝ) (f : R) (p : P) :
    D X (momentum m f p) - momentum m f (D X p) =
      Complex.I • momentum m (transport X f) p := by
  simp only [momentum,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,D_rise,d_D]
  module

theorem D_number (X : Vec R) (L : R) (p : P) :
    D X (number L p) = number L (D X p) + Complex.I • number (chart.dir X L) p := by
  induction p using creation_induction with
  | const z => rw [number_lit,number_lit,D_lit,map_zero,map_zero,smul_zero,add_zero]
  | add p q ih ik => simp only [map_add,ih,ik,smul_add]; abel
  | scale c p ih => simp only [map_smul,ih]; module
  | step f p ih =>
    simp only [number_rise,D_rise,map_add,map_smul,ih,transport_mul,rise_add]
    module

theorem D_generator (X : Vec R) (m : ℝ) (L : R) (p : P) :
    D X (generator m L p) - generator m L (D X p) =
      Complex.I • generator m (chart.dir X L) p := by
  simp only [generator,LinearMap.smul_apply,map_smul,D_number]
  module

theorem number_commute (L M : R) (p : P) :
    number L (number M p) = number M (number L p) := by
  induction p using creation_induction with
  | const z => rw [number_lit,number_lit,map_zero,map_zero]
  | add p q ih ik => simp only [map_add,ih,ik]
  | scale c p ih => rw [map_smul,map_smul,map_smul,map_smul,ih]
  | step f p ih =>
    simp only [number_rise,map_add,ih,mul_left_comm L M]
    abel

theorem generator_commute (m : ℝ) (L M : R) (p : P) :
    generator m L (generator m M p) = generator m M (generator m L p) := by
  simp only [generator,LinearMap.smul_apply,map_smul,number_commute L M]

#print axioms D_position
#print axioms D_momentum
#print axioms D_generator
#print axioms generator_commute
end ADM.Quantum.HalfFock.Oscillator
