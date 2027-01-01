import GowdyVolumeRotorPulse

/-! # Noncommuting generators in the cyclic fixed subspace

The constant wave is a momentum eigenstate with eigenvalue zero.
The nonlinear interaction gives a vector with nonzero momentum
component. Both statements hold after imposing cyclic invariance.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open Real VolumeGraph
open scoped InnerProductSpace
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

def unitVector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :=
  (‖x‖ : ℂ)⁻¹ • x

theorem unitVector_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x : E} (hx : x ≠ 0) : ‖unitVector x‖ = 1 := by
  rw [unitVector,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem unitVector_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (‖x‖ : ℂ) • unitVector x = x := by
  by_cases h : x = 0
  · simp [h,unitVector]
  exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)) x

def ready (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    fixed (lattice N m δ η hbar) := unitVector (flat N m δ η hbar)

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "D" => physical A
local notation "v" => ready N m δ η hbar

theorem ready_norm (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    ‖ready N m δ η hbar‖ = 1 :=
  unitVector_norm (flat_ne δ η hbar)

theorem ready_P (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar b : ℝ) :
    (physical (lattice N m δ η hbar)).P b (ready N m δ η hbar) = 0 := by
  rw [ready,unitVector,map_smul,physical_P_flat,smul_zero]

theorem ready_C (hN : 2 ≤ N) (hm : 3 ≤ m) (hη : 0 < η) (b : ℝ) (z : ℂ) :
    (D).C b v ≠ z • v := by
  intro h
  apply nonscalar hN hm hη δ hbar b z
  have he := congrArg (fun w => (‖flat N m δ η hbar‖ : ℂ) • w) h
  dsimp only at he
  rw [← map_smul,smul_comm _ z,ready,unitVector_smul] at he
  exact he

theorem flat_PC (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : 0 < δ) (hη : 0 < η) (hℏ : 0 < hbar) (b : ℝ) :
    (D).P b ((D).C b (flat N m δ η hbar)) ≠ 0 := by
  intro h
  have hz := pulse_transfer hN hm δ η hbar b
  dsimp only at hz
  rw [h] at hz
  have h₁ := Complex.ofReal_ne_zero.mpr (transfer_pos hδ hℏ).ne'
  have h₂ : 0 < 2 * (N:ℝ) * η ^ 2 := by have := NeZero.pos N; positivity
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h₁)
    (Complex.ofReal_ne_zero.mpr h₂.ne')) hz.symm

theorem ready_PC (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : 0 < δ) (hη : 0 < η) (hℏ : 0 < hbar) (b : ℝ) :
    (D).P b ((D).C b v) ≠ 0 := by
  intro h
  apply flat_PC hN hm hδ hη hℏ b
  have he := congrArg (fun w => (‖flat N m δ η hbar‖ : ℂ) • w) h
  dsimp only at he
  rw [← map_smul,← map_smul,ready,unitVector_smul,smul_zero] at he
  exact he

theorem noncommute (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : 0 < δ) (hη : 0 < η) (hℏ : 0 < hbar) (b : ℝ) :
    ¬Commute ((D).P b) ((D).C b) := by
  intro h
  have he := DFunLike.congr_fun h.eq v
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ready_P,map_zero] at he
  exact ready_PC hN hm hδ hη hℏ b he

theorem hamiltonians {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (B : VolumeProp.Model E) {b k l : ℝ} (h : ¬ Commute (B.P b) (B.C b)) (hkl : k ≠ l) :
    ¬Commute (VolumeProp.ham B k b) (VolumeProp.ham B l b) := by
  intro he
  have hn : l⁻¹ ≠ k⁻¹ := fun e => hkl (inv_injective e.symm)
  apply h
  have hzero : (l⁻¹-k⁻¹) • (B.P b * B.C b - B.C b * B.P b) = 0 := by
    have hx := he.eq
    simp only [VolumeProp.ham,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add] at hx
    rw [smul_comm k⁻¹ l⁻¹] at hx
    rw [sub_smul,smul_sub,smul_sub]
    have hh := sub_eq_zero.mpr hx
    convert hh using 1
    abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hn))

def regulator (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    VolumeProp.Model (fixed (lattice N m δ η hbar)) :=
  physical (lattice N m δ η hbar)

def DistinctScales {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (B : VolumeProp.Model E) (b : ℝ) : Prop :=
  ∀ {k l : ℝ}, k ≠ l → ¬Commute (VolumeProp.ham B k b) (VolumeProp.ham B l b)

theorem signed_noncommute (hN : 2 ≤ N) (hm : 3 ≤ m)
    (hδ : 0 < δ) (hη : 0 < η) (hℏ : 0 < hbar) (b : ℝ) :
    DistinctScales (regulator N m δ η hbar) b :=
  fun hkl => hamiltonians (regulator N m δ η hbar) (b := b)
    (noncommute hN hm hδ hη hℏ b) hkl

#print axioms DistinctScales
#print axioms hamiltonians
#print axioms regulator
#print axioms unitVector
#print axioms unitVector_norm
#print axioms unitVector_smul
#print axioms ready
#print axioms ready_norm
#print axioms ready_P
#print axioms ready_C
#print axioms flat_PC
#print axioms ready_PC
#print axioms noncommute
#print axioms signed_noncommute
end ADM.Gowdy.VolumeRotor
