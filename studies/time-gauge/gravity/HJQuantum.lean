import HJOperator
import HJExponential

/-! # A formal Wheeler--DeWitt state on each volume branch

At each gradient order the amplitude is an actual polynomial wave.
The action of the volume phase is defined by the finite double
commutator shift. Every lapse and every fixed spatial vector are
tested on this one series. No series in this file is evaluated at
a nonzero numerical value of its formal parameter.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Finset
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000

variable (c : ℝ) (N : R)

def amplitude := HJExp.wave M seed (correction c)

theorem amplitude_zero : amplitude c 0 = seed := HJExp.wave_zero _ _ _

theorem amplitude_nonzero : amplitude c ≠ 0 := by
  intro h
  have e : (amplitude c 0).val (flat 0) = 1 := by rw [amplitude_zero, seed_apply]
  rw [h] at e
  exact zero_ne_one e

theorem amplitude_first : amplitude c 1 = Complex.I • M (correction c 0) seed := by
  have h := HJExp.wave_step M seed (correction c) 0
  simpa only [Nat.cast_zero, zero_add, one_smul, Nat.antidiagonal_zero, sum_singleton,
    HJExp.wave_zero] using h

theorem spatial_solution (X : Vec R) (n : ℕ) : D X (amplitude c n) = 0 := by
  apply HJExp.spatial M seed (correction c) (D X) (D_seed X) _ n
  intro j
  have e := D_M X (correction c j)
  rw [show shiftAt X (correction c j) = 0 from spatial_phase c X (j+1), map_zero,
    smul_zero] at e
  exact sub_eq_zero.mp e

theorem quantum_recursion (hc : c ≠ 0) (n : ℕ) :
    tilted c N (amplitude c (n+1)) + M (curvature N) (amplitude c n) = 0 :=
  HJExp.solve M seed (correction c) (tilted c N) (pairAt N) volume (curvature N) c
    M_comm (tilted_seed c N) (tilted_first c N) (tilted_second c N)
    (system.first c hc N) (system.higher c hc N) n

/-- The double commutator expression formed from the original ADM
normal, with the gradient multiplier removed for order zero. -/
def dressed (Λ : ℝ) : Module.End ℂ Wave :=
  let A := H (Interaction.const 0) Λ N
  let V := mult metric.v
  A + (Complex.I*(c:ℂ)) • br A V + ((Complex.I*(c:ℂ))^2/2) • br (br A V) V -
    M (curvature N)

theorem dressed_eq (Λ : ℝ) (h : 3*c^2/8 = 2*Λ) : dressed c N Λ = tilted c N := by
  simp only [dressed, ← tilted_eq c N Λ h]
  apply LinearMap.ext
  intro p
  rw [LinearMap.sub_apply, LinearMap.add_apply, add_sub_cancel_right]

def Joint (Λ : ℝ) (p : ℕ → Wave) : Prop :=
  (∀ X n, D X (p n) = 0) ∧
  (∀ N, dressed c N Λ (p 0) = 0) ∧
  (∀ N n, dressed c N Λ (p (n+1)) + M (curvature N) (p n) = 0)

theorem solution (Λ : ℝ) (h : 3*c^2/8 = 2*Λ) (hc : c ≠ 0) :
    Joint c Λ (amplitude c) := by
  refine ⟨spatial_solution c, fun N => ?_, fun N n => ?_⟩
  · rw [dressed_eq c N Λ h, amplitude_zero]
    exact tilted_seed c N
  · rw [dressed_eq c N Λ h]
    exact quantum_recursion c N hc n

theorem branches (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ c : ℝ, 0 < c ∧ 3*c^2/8 = 2*Λ ∧
      amplitude c ≠ 0 ∧ Joint c Λ (amplitude c) ∧
      amplitude (-c) ≠ 0 ∧ Joint (-c) Λ (amplitude (-c)) := by
  let c := Real.sqrt (16 * Λ / 3)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have h : 3*c^2/8 = 2*Λ := by
    rw [show c^2 = 16 * Λ / 3 from Real.sq_sqrt (by positivity)]
    ring
  exact ⟨c,hc,h,amplitude_nonzero c,solution c Λ h hc.ne',
    amplitude_nonzero (-c), solution (-c) Λ (by rw [neg_sq, h]) (neg_ne_zero.mpr hc.ne')⟩

#print axioms amplitude_nonzero
#print axioms amplitude_first
#print axioms spatial_solution
#print axioms quantum_recursion
#print axioms solution
#print axioms branches
end ADM.Quantum.HJ
