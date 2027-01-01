import GowdyVolumeRotorExchange

/-! # A single-site second-field test configuration

The pulse has exactly two nonzero edges, including for N = 2. At
arbitrary time the corresponding amplitude of C on the constant
wave is 2Nη². A vanishing q component isolates the nonlinear transfer.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open Real VolumeGraph
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3200

def pulse (N m : ℕ) : Config N m := kick 0 (0,1)

theorem pulse_zeroQ (N m : ℕ) : zeroQ (pulse N m) := by
  intro i
  rw [pulse,kick_apply]
  split <;> rfl

variable {N m : ℕ}

theorem potential_zero [NeZero N] (δ η b : ℝ) :
    potential δ η b (0 : Config N m) = 0 := by
  simp [potential,wall,edgeQ,edgePsi,readQ,readPsi]

variable [NeZero m]

theorem pulse_read (hm : 3 ≤ m) (η : ℝ) (i : ZMod N) :
    readPsi η i (pulse N m) = if i = 0 then η else 0 := by
  rw [readPsi,pulse,kick_apply]
  split <;> simp [signed_one hm]

theorem pulse_wall (hN : 2 ≤ N) (hm : 3 ≤ m) (δ η b : ℝ) (i : ZMod N) :
    wall δ η b i (pulse N m) =
      (if i = -1 then ((spacing N)⁻¹ * η)^2 else 0) +
      (if i = 0 then ((spacing N)⁻¹ * η)^2 else 0) := by
  have h₁ : (1 : ZMod N) ≠ 0 := by rw [Ne,ZMod.one_eq_zero_iff]; omega
  have h₂ := neg_ne_zero.mpr h₁
  rw [(pulse_zeroQ N m).wall_eq,edgePsi,pulse_read hm,pulse_read hm]
  simp only [← eq_neg_iff_add_eq_zero]
  by_cases hi : i = -1
  · simp [hi,h₂]
  · by_cases hj : i = 0
    · simp [hj,Ne.symm h₂]
    · simp [hi,hj]

variable [NeZero N]

theorem pulse_potential (hN : 2 ≤ N) (hm : 3 ≤ m) (δ η b : ℝ) :
    potential δ η b (pulse N m) = 2 * N * η ^ 2 := by
  have hp := pi_pos
  have hn := NeZero.pos N
  simp only [potential,pulse_wall hN hm,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,spacing]
  field_simp
  ring

theorem pulse_physical (hN : 2 ≤ N) (hm : 3 ≤ m) (δ η hbar b : ℝ) :
    ((physical (lattice N m δ η hbar)).C b (flat N m δ η hbar) : Space N m) (pulse N m) =
      ((2 * N * η ^ 2 : ℝ) : ℂ) := by
  rw [physical_C_flat,pulse_potential hN hm]

theorem pulse_transfer (hN : 2 ≤ N) (hm : 3 ≤ m) (δ η hbar b : ℝ) :
    let D := physical (lattice N m δ η hbar)
    (D.P b (D.C b (flat N m δ η hbar)) : Space N m) (pulse N m) =
      -Complex.I * (transfer δ hbar : ℂ) * ((2 * N * η ^ 2 : ℝ) : ℂ) := by
  dsimp only
  rw [physical_P,physical_C]
  change P (lattice N m δ η hbar) (C (lattice N m δ η hbar) b (uniform (Config N m)))
    (pulse N m) = _
  rw [(pulse_zeroQ N m).PC hm,pulse_potential hN hm]

theorem nonscalar (hN : 2 ≤ N) (hm : 3 ≤ m) {η : ℝ} (hη : 0 < η)
    (δ hbar b : ℝ) (z : ℂ) :
    (physical (lattice N m δ η hbar)).C b (flat N m δ η hbar) ≠
      z • flat N m δ η hbar := by
  intro h
  have he (c : Config N m) := congrArg
    (fun x : fixed (lattice N m δ η hbar) => (x : Space N m) c) h
  have hv (c : Config N m) : (potential δ η b c : ℂ) = z := by
    have h₁ := he c
    dsimp only at h₁
    rw [physical_C_flat] at h₁
    exact h₁.trans (mul_one z)
  have hi : 0 < 2 * (N:ℝ) * η ^ 2 := by have := NeZero.pos N; positivity
  have hz := (hv (pulse N m)).trans (hv 0).symm
  rw [pulse_potential hN hm,potential_zero,Complex.ofReal_zero] at hz
  exact (Complex.ofReal_ne_zero.mpr hi.ne') hz

#print axioms pulse
#print axioms pulse_zeroQ
#print axioms potential_zero
#print axioms pulse_read
#print axioms pulse_wall
#print axioms pulse_potential
#print axioms pulse_physical
#print axioms pulse_transfer
#print axioms nonscalar
end ADM.Gowdy.VolumeRotor
