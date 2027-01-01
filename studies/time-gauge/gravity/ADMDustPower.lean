import DustOrder
import ADMKernelObstruction
import ADMLinearLapse

/-!
# The unit-lapse cyclic sequence in the spatial constraint kernel

The normal is used here as a reduced generator. Only spatial constraints
are imposed. The unit-lapse normal is not itself set to zero.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

variable (u : Interaction) (Λ : ℝ)

def dustPower (n : ℕ) : Wave := (H u Λ 1 ^ n) (region.realWave (.lit 1))

theorem dustPower_zero : dustPower u Λ 0 = region.realWave (.lit 1) := by
  rw [dustPower, pow_zero, Module.End.one_apply]

theorem dustPower_step (n : ℕ) : H u Λ 1 (dustPower u Λ n) = dustPower u Λ (n+1) := by
  rw [dustPower, dustPower, pow_succ', Module.End.mul_apply]

theorem dustPower_spatial (X : Vec R) (n : ℕ) : D X (dustPower u Λ n) = 0 := by
  induction n with
  | zero =>
    rw [dustPower_zero, D, Region.realWave, Calculus.D_wave]
    apply Subtype.ext
    funext z
    change -Complex.I * Domain.amp _ _ _ z = 0
    simp [Domain.amp]
  | succ n ih =>
    have e := DH u Λ 1 X
    have h : chart.dir X 1 = 0 := by
      simp [Electric.Chart.dir, Derivation.map_one_eq_zero]
    rw [h, H_zero, smul_zero] at e
    have same : D X * H u Λ 1 = H u Λ 1 * D X := sub_eq_zero.mp e
    rw [← dustPower_step, ← Module.End.mul_apply, same, Module.End.mul_apply, ih, map_zero]

theorem dustPower_real (n : ℕ) :
    dustPower u Λ n = region.realWave ((normal u Λ 1).unitIter n) := by
  induction n with
  | zero => exact dustPower_zero u Λ
  | succ n ih =>
    rw [← dustPower_step, ih, H, Region.realWave, Calculus.H_wave]
    apply Subtype.ext
    funext z
    simp [Region.realWave, Domain.wave, Domain.amp, Calculus.Normal.unitIter]

theorem dustPower_layer (n : ℕ) : dustPower u Λ n ∈ region.calculus.layer (n+1) := by
  rw [dustPower_real, Region.realWave, region.locality.mem_layer]
  refine ⟨(normal u Λ 1).unitIter_below region.locality (differential u Λ 1) n, ?_⟩
  intro q vs _
  simp only [Calculus.val, Calculus.frozen, Poly.iter_zero, Poly.ev_lit]

theorem dustPower_top (n : ℕ) (z : Q) (w : Fields J) :
    region.calculus.val z (region.calculus.frozen z (List.replicate n w)
      ((normal u Λ 1).unitIter n)) =
        (n.factorial : ℝ) * region.calculus.dirAt z w (normal u Λ 1).U ^ n :=
  (normal u Λ 1).unitIter_top region.locality (differential u Λ 1) z w n

theorem dustPower_independent
    (h : ∃ z w, region.calculus.dirAt z w (normal u Λ 1).U ≠ 0) :
    LinearIndependent ℂ (dustPower u Λ) := by
  obtain ⟨z,w,hw⟩ := h
  apply Calculus.independent_layers _ region.locality.layer_mono _ (dustPower_layer u Λ)
  intro n hn
  rw [dustPower_real, Region.realWave, region.locality.mem_layer] at hn
  have e := hn.1 z (List.replicate n w) (List.length_replicate ..)
  rw [dustPower_top] at e
  exact (mul_ne_zero (by exact_mod_cast n.factorial_ne_zero) (pow_ne_zero n hw)) e

#print axioms dustPower_step
#print axioms dustPower_spatial
#print axioms dustPower_real
#print axioms dustPower_layer
#print axioms dustPower_top
#print axioms dustPower_independent
end ADM.Quantum
