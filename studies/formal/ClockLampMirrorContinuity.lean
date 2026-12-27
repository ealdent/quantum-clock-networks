import Formal.ClockLampMirrorUniform

/-!
Continuity in the unknown origin holds uniformly over
all real offsets. The raw phases at two close origins
stay equally close after every additional common delay.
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
variable {Y : Type} {b c : Bool}

open Filter Topology

theorem small (a t : ℝ) (e : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∀ i, ‖wave a u i - wave a t i‖ < ε := by
  apply eventually_all.mpr
  intro i
  have j : Continuous (fun r => ‖wave a r i - wave a t i‖) := by
    unfold wave LampLimit.dial rotation
    fun_prop
  exact j.continuousAt.eventually_lt (continuousAt_const (y:=ε)) (by simpa using e)

theorem constant_gap (s : ℝ) (f : Bool) (i : Fin 5) :
    ‖wave a (delay u f s) i - wave a (delay t f s) i‖ = ‖wave a u i - wave a t i‖ := by
  simp only [delay,wave,LampLimit.dial,Onset.shift,← sub_mul,norm_mul,mod_one,mul_one]

theorem uniform_origin (μ ν : ℂ) (a t : ℝ) (e : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∀ f s,
      |response μ ν a (delay u f s) - response μ ν a (delay t f s)| ≤ ε := by
  let r := LampOrbit.cost (amplitudes μ ν) ^ 2
  let z := ε / (2*r+1)
  have j : 0 ≤ r := sq_nonneg _
  have k : 0 < 2*r+1 := by positivity
  have d : 0 < z := div_pos e k
  have v : 2*z*r ≤ ε := by
    have w : z*(2*r+1) = ε := div_mul_cancel₀ _ k.ne'
    linarith
  filter_upwards [small a t d] with u l
  intro f s
  refine (LampOrbit.stable (amplitudes μ ν) (norm_wave a _) (norm_wave a _) ?_).trans v
  exact fun i => by rw [constant_gap];exact l i

theorem close_columns (μ ν : ℂ) (a t : ℝ) (e : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∀ f b c s,
      |column μ ν a u f b c s - column μ ν a t f b c s| ≤ ε := by
  filter_upwards [uniform_origin μ ν a t e,uniform_origin 1 1 a t e] with u x y
  intro f b c s
  unfold column
  split
  · exact y f s
  exact x f s

end ClockNetwork.LampMirror
