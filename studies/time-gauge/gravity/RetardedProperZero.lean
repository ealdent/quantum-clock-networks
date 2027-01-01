import RetardedProperPath
import GravStationaryLimit
import TorusExact

/-! # The zero-field response for arbitrary smooth metric and interaction -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


/-- Potential curvature after the conformal volume response of the interaction.
Supply the interaction including the constant cosmological term. -/
def frequencySq (u : Interaction) : ℝ :=
  eval 0 (region.read (flat 0) (mass u))

theorem frequency_eq (u : Interaction) (Λ : ℝ) :
    frequencySq (Half.effective u Λ) =
      eval 0 (region.read (flat 0) (Chern.nextInteraction u).slope) -
      3/16 * (eval 0 (region.read (flat 0) u.val) + 2*Λ) := by
  have he : (Chern.nextInteraction (Half.effective u Λ)).slope =
      (Chern.nextInteraction u).slope := by
    change region.linearChange (pack (0,1)) (u.slope + 0) = region.linearChange (pack (0,1)) u.slope
    rw [add_zero]
  have hv : (Half.effective u Λ).val = u.val + constR L (2*Λ) := rfl
  rw [frequencySq,mass,he,hv]
  simp only [read_sub,map_mul,map_add,map_pow,map_one,read_scalar,show phi (flat 0) = 0 from rfl,
    map_zero,map_sub,coeff,constR,AlgHom.commutes]
  rw [show algebraMap ℝ ℝ (3/16) = 3/16 from rfl,show algebraMap ℝ ℝ 2 = 2 from rfl,
    show algebraMap ℝ ℝ Λ = Λ from rfl]
  ring

theorem read_interaction_zero (u : Interaction) (z : Q) (h : phi z = 0) :
    region.read z u.val = constR R (eval 0 (region.read (flat 0) u.val)) := by
  have e : region.read z u.val = region.read (flat 0) u.val :=
    detect_field fun f => GravStationary.same_scalar_integral u f h
  have hd (i : I) : chart.d i (region.read (flat 0) u.val) = 0 := by
    rw [← Region.read_space,u.spatial,map_mul,Region.read_space,read_scalar,
      show phi (flat 0) = 0 from rfl,map_zero,mul_zero]
  have he := scalar_of_d_zero _ hd
  have hr := congrArg (eval 0) he
  rw [AlgHom.commutes] at hr
  rw [e,hr]
  exact he

theorem read_mass_zero (u : Interaction) (z : Q) (h : phi z = 0) :
    region.read z (mass u) = constR R (frequencySq u) := by
  have e : region.read z (Chern.nextInteraction u).slope =
      constR R (eval 0 (region.read (flat 0) (Chern.nextInteraction u).slope)) :=
    read_interaction_zero (Chern.nextInteraction (Chern.nextInteraction u)) z h
  rw [frequencySq,mass,read_sub,read_sub,e]
  simp only [map_mul,map_add,map_pow,map_one,read_scalar,h,show phi (flat 0) = 0 from rfl,
    map_zero,map_sub,read_interaction_zero u z h,coeff,constR,AlgHom.commutes]
  rfl

theorem coupling_zero (u : Interaction) (z : Q) (f k : R) (h : phi z = 0) :
    coupling u z f k = frequencySq u * avg (f*k) := by
  rw [coupling_exact,read_mass_zero u z h,mul_comm (f*k),constR,← Algebra.smul_def,
    map_smul,smul_eq_mul]

theorem proper_zero_scaled (u : Interaction) (Λ : ℝ) (z : Q) (t : ℝ) (f k : R) :
    proper u Λ (rescale (4/3*t) (fixed z 0)) f k =
      ((Real.exp (-4/3*t) * correction z f k +
        frequencySq (Half.effective u Λ) * avg (f*k) : ℝ) : ℂ) := by
  rw [proper_eq,geometric_scale,coupling_scale,geometric_zero,coupling_zero _ _ _ _ rfl]

#print axioms frequency_eq
#print axioms read_mass_zero
#print axioms coupling_zero
#print axioms proper_zero_scaled
end ADM.Quantum.Retarded
