import SliceWeylMode
import SliceWeylPacket

/-! # From the real canonical plane to creation coefficients

The creation functional is the standard oscillator convention
Q = √(ℏ/2)(a + a†), P = i√(ℏ/2)(a† − a).
The signed creation coefficient is in the basis
a₊ = (a_cos − i a_sin) / √2. -/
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
open TorusSpace (Point eval)
variable {k : Momentum}

/-- Evaluate a conformal tidal component using the actual normalized
Hamiltonian solutions. The last three arguments are spatial phase, position
and momentum of the free canonical plane. -/
def read (c : ℝ) (hk : k ≠ 0) (d : Fin 2) (u : Slot) (t : ℝ) (x : Point)
    (r Q P : ℝ) : ℝ :=
  let f := unitSolution c (freq k) (LatticeTT.freq_pos hk) Q P
  let W := conformal f k (pol k d) r t x
  match u with
  | .E i j => electric W i j
  | .B i j => magnetic W i j

abbrev Quadratures := ℝ → ℝ → ℝ → ℝ

def standingCreation (h : ℝ) (F : Quadratures) (r : ℝ) : ℂ :=
  (Real.sqrt (h/2) : ℂ) * ((F r 1 0 : ℂ) + Complex.I * (F r 0 1 : ℂ))

def signedCreation (h : ℝ) (F : Quadratures) : ℂ :=
  (standingCreation h F (π/2) - Complex.I * standingCreation h F 0) / (Real.sqrt 2 : ℂ)

theorem phase_trig (s : ℝ) :
    phase s = (Real.cos s : ℂ) + Complex.I * (Real.sin s : ℂ) := by
  rw [phase,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,mul_comm Complex.I]

theorem read_E (c : ℝ) (hk : k ≠ 0) (d : Fin 2) (i j : I) (t : ℝ) (x : Point)
    (r Q P : ℝ) :
    read c hk d (.E i j) t x r Q P =
      freq k ^ 2 * Real.sqrt (2 / freq k) / (2 * size c t) *
        (Real.cos (freq k * DeSitter.eta c t) * Q + Real.sin (freq k * DeSitter.eta c t) * P) *
        Real.sin (angle k x + r) * pol k d i j := by
  dsimp only [read,unitSolution]
  rw [electric_solution c hk (LatticeTT.pol_tt hk d)]
  simp only [Pi.smul_apply,smul_eq_mul,DeSitter.cosine,DeSitter.rot,Gowdy.UV.Step.top,
    LocalHessian.sine_eval,LocalHessian.phase,angle]
  ring

theorem read_B (c : ℝ) (hk : k ≠ 0) (d : Fin 2) (i j : I) (t : ℝ) (x : Point)
    (r Q P : ℝ) :
    read c hk d (.B i j) t x r Q P =
      freq k * Real.sqrt (2 / freq k) / (2 * size c t) *
        (-Real.sin (freq k * DeSitter.eta c t) * Q + Real.cos (freq k * DeSitter.eta c t) * P) *
        Real.cos (angle k x + r) * turn k (pol k d) i j := by
  dsimp only [read,unitSolution]
  rw [magnetic_solution c hk (LatticeTT.pol_tt hk d)]
  simp only [Pi.smul_apply,smul_eq_mul,DeSitter.sine,DeSitter.rot,Gowdy.UV.Step.bot,
    LocalHessian.cosine_eval,LocalHessian.phase,angle]
  ring

theorem creation_E (c h : ℝ) (hk : k ≠ 0) (d : Fin 2) (i j : I) (t : ℝ) (x : Point)
    (r : ℝ) :
    standingCreation h (read c hk d (.E i j) t x) r =
      (Complex.ofReal (Real.sqrt (h/2) * (freq k ^ 2 * Real.sqrt (2 / freq k) / (2 * size c t)) *
        pol k d i j) : ℂ) * phase (freq k * DeSitter.eta c t) * Real.sin (angle k x + r) := by
  simp only [standingCreation,read_E,mul_zero,mul_one,add_zero,zero_add,phase_trig,
    Complex.ofReal_mul]
  ring

theorem creation_B (c h : ℝ) (hk : k ≠ 0) (d : Fin 2) (i j : I) (t : ℝ) (x : Point)
    (r : ℝ) :
    standingCreation h (read c hk d (.B i j) t x) r =
      (Complex.ofReal (Real.sqrt (h/2) * (freq k * Real.sqrt (2 / freq k) / (2 * size c t)) *
        turn k (pol k d) i j) : ℂ) * (Complex.I * phase (freq k * DeSitter.eta c t)) *
        Real.cos (angle k x + r) := by
  simp only [standingCreation,read_B,mul_zero,mul_one,add_zero,zero_add,phase_trig,
    Complex.ofReal_mul,Complex.ofReal_neg]
  rw [mul_add Complex.I,← mul_assoc Complex.I Complex.I,Complex.I_mul_I]
  ring

#print axioms read_E
#print axioms read_B
#print axioms creation_E
#print axioms creation_B
end ADM.Slice.Tidal.Mode
