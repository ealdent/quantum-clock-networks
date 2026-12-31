import SliceWeylCrossoverJoint

/-! # Taking the observation-time and carrier limits in either order -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Crossover
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open Branch.Coherent (select select_apply select_projection)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

theorem fixed_reserve (R : ℕ) :
    Tendsto (line R) atTop (𝓝 0) :=
  Line.unit (detector R) (physical R) (physical R)

/-- The would-be unit-gap response at a fixed nonzero observation duration. -/
def target (T : ℝ) : ℂ := shape T / 2 + shape (2*T) / 4 + 1 / 4

theorem fixed_duration {T : ℝ} (hT : T ≠ 0) :
    Tendsto (fun R : ℕ => line R T) atTop (𝓝 (target T)) := by
  have h : Tendsto (fun R : ℕ => (2 + δ R)*T) atTop (𝓝 (2*T)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := (2:ℝ))).add delta_zero).mul_const T
  have h' : Tendsto (fun R : ℕ => -(δ R)*T) atTop (𝓝 0) := by
    simpa only [neg_zero,zero_mul] using delta_zero.neg.mul_const T
  have hh : Tendsto (fun R : ℕ => shape (-(δ R)*T)) atTop (𝓝 1) := by
    rw [← shape_zero]
    exact shape_continuous.continuousAt.tendsto.comp h'
  have h₂ : Tendsto (fun R : ℕ => shape ((2+δ R)*T)) atTop (𝓝 (shape (2*T))) :=
    shape_continuous.continuousAt.tendsto.comp h
  refine (((tendsto_const_nhds (x := shape T / 2)).add (h₂.div_const 4)).add
    (hh.div_const 4)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with R hR
  exact (line_exact hR hT).symm

theorem target_limit : Tendsto target atTop (𝓝 (1/4)) := by
  have h₁ : Tendsto shape atTop (𝓝 0) :=
    shape_decay (tendsto_atTop_mono (fun x : ℝ => le_abs_self x) tendsto_id)
  have h₂ : Tendsto (fun T : ℝ => shape (2*T)) atTop (𝓝 0) :=
    h₁.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  simpa only [target,zero_div,zero_add] using
    ((h₁.div_const 2).add (h₂.div_const 4)).add_const (1/4)

/-- Both inner limits exist on the positive durations used here. -/
theorem time_first :
    Tendsto (fun R : ℕ => limUnder atTop (line R)) atTop (𝓝 0) := by
  simp only [(fixed_reserve _).limUnder_eq]
  exact tendsto_const_nhds

theorem reserve_first :
    Tendsto (fun T : ℝ => limUnder atTop (fun R : ℕ => line R T)) atTop (𝓝 (1/4)) := by
  refine target_limit.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (fixed_duration hT.ne').limUnder_eq.symm

theorem unequal_limits :
    limUnder atTop (fun R : ℕ => limUnder atTop (line R)) ≠
    limUnder atTop (fun T : ℝ => limUnder atTop (fun R : ℕ => line R T)) := by
  rw [time_first.limUnder_eq,reserve_first.limUnder_eq]
  norm_num

/-- First destructive interference when the phase slip reaches one full turn. -/
theorem first_zero {ι : Type*} {l : Filter ι} {R : ι → ℕ} {T : ι → ℝ}
    (hR : Tendsto R l atTop) (hT : Tendsto T l atTop)
    (h : Tendsto (fun i => T i / (R i:ℝ)) l (𝓝 (4*π))) :
    Tendsto (fun i => line (R i) (T i)) l (𝓝 0) := by
  have he := finite_sinc hR hT h
  rw [show 4*π/4 = π by ring,Real.sinc_of_ne_zero Real.pi_pos.ne',Real.sin_pi,zero_div,
    Complex.ofReal_zero,mul_zero,zero_div] at he
  exact he

#print axioms fixed_reserve
#print axioms fixed_duration
#print axioms unequal_limits
#print axioms first_zero
end ADM.Slice.Tidal.Fock.Crossover
