import Formal.ClockSpectralDirectionRatios
import Formal.ClockLampDirectionRecover
import Formal.ClockOnsetSpacing

/-!
A reduced finite Fourier description of real readings.
Equal frequencies inside one output channel have been
added together, with vanishing sums removed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpectralDirection
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] {ω : I → ℝ} {z c : I → ℂ} {ε : ℝ}
open Onset
variable {label : I → J} {p : J → ℝ → ℝ} {t h : ℝ} {f : Bool}

def group (label : I → J) (j : J) := univ.filter (fun i => label i = j)

structure Expansion (label : I → J) (ω : I → ℝ) (c : I → ℂ) (p : J → ℝ → ℝ) : Prop where
  active : ∀ i, c i ≠ 0
  distinct : ∀ j, Set.InjOn ω (group label j)
  formula : ∀ j s, (p j s : ℂ) = Onset.signal (group label j) ω c s

def offset (p : J → ℝ → ℝ) (t : ℝ) (f : Bool) (j : J) (s : ℝ) :=
  p j (t + if f then s else -s)

def amplitudes (ω : I → ℝ) (c : I → ℂ) (t : ℝ) (f : Bool) (i : I) :=
  if f then c i * rotation (ω i) t else conj (c i * rotation (ω i) t)

theorem series (r : Expansion label ω c p) (j : J) (s t : ℝ) (f : Bool) :
    (offset p t f j s:ℂ) =
      Onset.signal (group label j) ω (amplitudes ω c t f) s := by
  cases f
  · rw [← Complex.conj_ofReal (offset ..),offset,if_neg (by decide),r.formula]
    simp only [Onset.signal,map_sum,map_mul,Onset.shift,flip_time,amplitudes,Bool.false_eq_true,
      if_false]
    exact sum_congr rfl fun i _ => by
      rw [show rotation (-(ω i)) (-s) = rotation (ω i) s by simp [rotation]]
      ring
  simp only [offset,if_true,r.formula,Onset.signal,Onset.shift,amplitudes,mul_assoc]

omit [Fintype I] in
theorem norm_amplitudes (ω : I → ℝ) (c : I → ℂ) (t : ℝ) (f : Bool) (i : I) :
    ‖amplitudes ω c t f i‖ = ‖c i‖ := by
  cases f <;> simp [amplitudes,mod_one]

end ClockNetwork.SpectralDirection
