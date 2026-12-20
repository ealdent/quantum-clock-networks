import Formal.ClockLampMirrorTarget
import Formal.ClockLampOrbitStability

/-!
Intensity is insensitive to a common phase and to
complex conjugation. A phase perturbation of size ε on
each band moves one probability by at most 2ε.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampMirror
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}
open LampDirection
variable {μ ν : ℂ} {u ε : ℝ} {f g : Bool}

theorem amplitude (x : Fin 5 → ℂ) :
    pulse (amplitudes 1 1) x = LampReturn.center LampLimit.mass x := by
  simp [pulse,amplitudes,mask,LampReturn.center]

theorem reflected (x : Fin 5 → ℂ) (c : ℂ) :
    pulse (amplitudes 1 1) (fun i => c * conj (x i)) =
      c * conj (LampReturn.center LampLimit.mass x) := by
  simp only [amplitude,LampReturn.center,map_sum,map_mul,Complex.conj_ofReal,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem perturb (w : ∑ i, LampLimit.mass i = 1)
    {x y : Fin 5 → ℂ} (m : ∀ i, ‖x i‖ = 1) (n : ∀ i, ‖y i‖ = 1) {c : ℂ} (p : ‖c‖ = 1)
    (l : ∀ i, ‖x i - c * conj (y i)‖ < ε) :
    |Complex.normSq (LampReturn.center LampLimit.mass x) -
     Complex.normSq (LampReturn.center LampLimit.mass y)| ≤ 2*ε := by
  have k : LampOrbit.cost (amplitudes 1 1) = 1 := by
    simp only [LampOrbit.cost,amplitudes,mask,ite_self,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (LampReturn.positive _),w]
  have g (i : Fin 5) : ‖c * conj (y i)‖ = 1 := by simp [p,n]
  have r := LampOrbit.stable (amplitudes 1 1) m g l
  rw [amplitude,reflected,Complex.normSq_mul,Complex.normSq_eq_norm_sq c,p,one_pow,
    one_mul,Complex.normSq_conj,k,one_pow,mul_one] at r
  exact r

theorem norm_phase (h : Complex.normSq α = 1) (k : Complex.normSq β = 1)
    (i : Fin 5) : ‖lampPhase α β a t i‖ = 1 :=
  length_one (modulus h k i)

end ClockNetwork.LampMirror
