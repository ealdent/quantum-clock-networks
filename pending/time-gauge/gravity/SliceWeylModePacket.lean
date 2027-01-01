import SliceWeylModeSigned

/-! # Exact link to the spatially smeared Fock packet

Each coefficient uses a single factor of the Fourier area. The common
normalization √ℏ/(2a) is for conformal Weyl. Tetrad components have
√ℏ/(2a³). No zero-frequency oscillator is introduced. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open HJ.Flow
open LatticeTT (freq pol turn)
open WaveSharp (Momentum angle phase)
open Smear (Profile)
open TorusSpace (Point)
variable {k : Momentum} {h δ : ℝ}

theorem frequency (k : Momentum) : freq k = Scalar.omega k := rfl

theorem signal_exact (p : Profile δ) (k : Momentum) (d : Fin 2) (u : Slot) :
    signal p k d u = area p k * Real.sqrt (freq k ^ 3 / 2) * signedFactor k d u := by
  cases u <;> simp only [signal,Tidal.amplitude,signedFactor,← mul_assoc,
    strength_signal,frequency]

private theorem turn_neg (k : Momentum) (A : Tensor ℝ) : turn (-k) A = -(turn k A) := by
  funext i j
  fin_cases i <;> simp [turn] <;> ring

theorem opposite_creation (c h : ℝ) (hk : k ≠ 0) (d : Fin 2) (u : Slot)
    (t : ℝ) (x : Point) :
    signedCreation h (read c (neg_ne_zero.mpr hk) d u t x) =
      (standingCreation h (read c hk d u t x) (π/2) +
        Complex.I * standingCreation h (read c hk d u t x) 0) / (Real.sqrt 2:ℂ) := by
  cases u with
  | E i j =>
    simp only [signedCreation,creation_E,WaveSharp.angle_neg,frequency,
      energy_neg,LatticeTT.pol_neg,Real.sin_add_pi_div_two,Real.cos_neg,
      add_zero,Real.sin_neg,Complex.ofReal_neg]
    ring
  | B i j =>
    simp only [signedCreation,creation_B,WaveSharp.angle_neg,frequency,
      energy_neg,LatticeTT.pol_neg,turn_neg,Pi.neg_apply,Real.cos_add_pi_div_two,
      Real.sin_neg,neg_neg,add_zero,Real.cos_neg,mul_neg,Complex.ofReal_neg]
    ring

/-- No extra multiplicity factor arises on passing to signed momenta. -/
theorem signed_norm (c h : ℝ) (hk : k ≠ 0) (d : Fin 2) (u : Slot)
    (t : ℝ) (x : Point) :
    ‖signedCreation h (read c hk d u t x)‖^2 +
    ‖signedCreation h (read c (neg_ne_zero.mpr hk) d u t x)‖^2 =
    ‖standingCreation h (read c hk d u t x) (π/2)‖^2 +
    ‖standingCreation h (read c hk d u t x) 0‖^2 := by
  rw [opposite_creation c h hk d u t x]
  let C := standingCreation h (read c hk d u t x) (π/2)
  let S := standingCreation h (read c hk d u t x) 0
  have hp := parallelogram_law_with_norm ℂ C (Complex.I * S)
  rw [norm_mul,Complex.norm_I,one_mul] at hp
  simp only [signedCreation,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  dsimp only [C,S] at hp
  linarith only [hp]

/-- The actual positive-frequency creation vector of the linear readout,
with the common factor restored, agrees coefficient by coefficient with
Tidal.packet at conformal time η(t). -/
theorem packet_link (p : Profile δ) (c : ℝ) (hh : 0 ≤ h) (hk : k ≠ 0)
    (d : Fin 2) (u : Slot) (t : ℝ) (x : Point) :
    (area p k : ℂ) * signedCreation h (read c hk d u t x) =
      Complex.ofReal (Real.sqrt h / (2 * size c t)) *
        packet p u (DeSitter.eta c t) x (k,d) := by
  rw [signed_read c hh hk,packet]
  simp only [signal_exact,frequency,Complex.ofReal_mul]
  ring

/-- Background orthonormal components include the additional a⁻² of
localWeyl_eq. -/
theorem packet_local (p : Profile δ) (c : ℝ) (hh : 0 ≤ h) (hk : k ≠ 0)
    (d : Fin 2) (u : Slot) (t : ℝ) (x : Point) :
    Complex.ofReal ((size c t ^ 2)⁻¹) * ((area p k : ℂ) * signedCreation h (read c hk d u t x)) =
      Complex.ofReal (Real.sqrt h / (2 * size c t ^ 3)) *
        packet p u (DeSitter.eta c t) x (k,d) := by
  rw [packet_link p c hh,← mul_assoc,← Complex.ofReal_mul]
  congr 2
  ring

/-- The radiative response excludes the separately treated homogeneous
shear. The equality includes the zero momentum slot of the packet. -/
def radiative (p : Profile δ) (c h : ℝ) (u : Slot) (t : ℝ) (x : Point)
    (m : Fock.Mode) : ℂ := by
  classical
  exact if hk : m.1 = 0 then 0 else
    (area p m.1 : ℂ) * signedCreation h (read c hk m.2 u t x)

theorem radiative_eq (p : Profile δ) (c : ℝ) (hh : 0 ≤ h) (u : Slot)
    (t : ℝ) (x : Point) :
    radiative p c h u t x =
      Complex.ofReal (Real.sqrt h / (2 * size c t)) • packet p u (DeSitter.eta c t) x := by
  funext m
  obtain ⟨k,d⟩ := m
  by_cases hk : k = 0
  · subst k
    simp [radiative,packet_zero]
  · simpa only [radiative,dif_neg hk,Pi.smul_apply,smul_eq_mul] using
      packet_link p c hh hk d u t x

#print axioms opposite_creation
#print axioms signed_norm
#print axioms radiative_eq
#print axioms signal_exact
#print axioms packet_link
#print axioms packet_local
end ADM.Slice.Tidal.Mode
