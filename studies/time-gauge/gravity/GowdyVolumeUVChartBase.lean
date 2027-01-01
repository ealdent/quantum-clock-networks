import GowdyVolumeUVShearBase

/-! # Momentum shear of each real scaled polarization

The frequency-zero mode is a free particle throughout. For a positive
frequency the shear is linear in the signed momentum k conjugate to
minus the scale coordinate. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Scale
open Real Back Cross.VolumeMovingForm
open scoped Interval
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 920000
set_option maxRecDepth 3000

/-- The convention for division by zero makes the zero mode inert. -/
def alpha (ν : ℕ) (b : ℝ) : ℝ := exp (-b) / (8*π*(ν:ℝ))

def g (k b : ℝ) (ν : ℕ) : ℝ := k * alpha ν b

def Pbar (k b : ℝ) (ν : ℕ) (Q P : ℝ) : ℝ := P + g k b ν * Q

/-- Hamiltonian in the sheared coordinates. The last argument is the
new momentum and the cross term has disappeared. -/
def Hbar (k b : ℝ) (ν : ℕ) (Q R : ℝ) : ℝ :=
  if ν = 0 then 2*π/k * R^2
  else 2*π*ν*exp b/k * (R^2 + Q^2) + g k b ν * Q^2/4

theorem zero_mode (k b Q P : ℝ) :
    alpha 0 b = 0 ∧ g k b 0 = 0 ∧ Pbar k b 0 Q P = P ∧
    Hbar k b 0 Q P = scaled k b 0 Q P := by
  simp [alpha, g, Pbar, Hbar, scaled]

theorem alpha_rate (ν : ℕ) {a db : ℝ} {b : ℝ → ℝ} (hb : HasDerivAt b db a) :
    HasDerivAt (fun t => alpha ν (b t)) (-alpha ν (b a) * db) a := by
  refine (hb.neg.exp.div_const (8*π*(ν:ℝ))).congr_deriv ?_
  simp only [alpha, Pi.neg_apply]
  ring

theorem g_omega (k b : ℝ) (n : ℕ) :
    g k b (n+1) = shearRate (omega k n) b := by
  rw [g, alpha, Nat.cast_succ, shearRate_omega]

theorem quarter_product {k : ℝ} (hk : k ≠ 0) (b : ℝ) {ν : ℕ} (hν : ν ≠ 0) :
    2*π*ν*exp b/k * g k b ν = 1/4 := by
  have hp : 0 < (ν:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hν)
  rw [g, alpha, Real.exp_neg]
  field_simp
  ring

theorem Hbar_eq {k : ℝ} (hk : k ≠ 0) (b : ℝ) (ν : ℕ) (Q P : ℝ) :
    Hbar k b ν Q (Pbar k b ν Q P) = scaled k b ν Q P + g k b ν * Q^2/2 := by
  by_cases hν : ν = 0
  · subst ν
    obtain ⟨_, hg, hp, hh⟩ := zero_mode k b Q P
    rw [hp, hh, hg, zero_mul, zero_div, add_zero]
  rw [Hbar, if_neg hν, Pbar, scaled, if_neg hν]
  linear_combination (2*P*Q + g k b ν * Q^2) * quarter_product hk b hν

theorem angular_shear (k b : ℝ) (ν : ℕ) (Q₁ Q₂ P₁ P₂ : ℝ) :
    Q₁ * Pbar k b ν Q₂ P₂ - Q₂ * Pbar k b ν Q₁ P₁ = Q₁*P₂ - Q₂*P₁ := by
  unfold Pbar
  ring

/-- Complex oscillator coordinates in creation, annihilation order. -/
def spinor (Q P : ℝ) : ℂ × ℂ :=
  (Mode.scale * ((Q:ℂ) - Complex.I * P), Mode.scale * ((Q:ℂ) + Complex.I * P))

theorem kick_spinor (k b : ℝ) (ν : ℕ) (Q P : ℝ) :
    kick (g k b ν) (spinor Q P) = spinor Q (Pbar k b ν Q P) := by
  apply Prod.ext <;> simp only [kick, spinor, Pbar, Complex.ofReal_add, Complex.ofReal_mul] <;> ring

#print axioms alpha
#print axioms g
#print axioms Pbar
#print axioms Hbar
#print axioms zero_mode
#print axioms alpha_rate
#print axioms g_omega
#print axioms quarter_product
#print axioms Hbar_eq
#print axioms angular_shear
#print axioms spinor
#print axioms kick_spinor

end ADM.Gowdy.VolumeUV.Scale
