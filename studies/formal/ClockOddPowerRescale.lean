import Formal.ClockOddPowerLeading

/-!
Rescale the short-time limit by any fixed real date, including zero and negative offsets. All real parts tend to one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}
open OddLag (center mean moment wave First Centered Balanced)
open Asymptotics

theorem positive_map (h : 0 < a) :
    Tendsto (fun t : ℝ => a*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).const_mul a
  filter_upwards [self_mem_nhdsWithin] with t e
  exact mul_pos h e

theorem positive_scale (h : First p f k) (b : 0 < a) :
    Tendsto (fun t : ℝ => (OddLag.wave p f (a*t)).im / t^(2*k+1)) (𝓝[>] 0)
      (𝓝 (scale p f k * a^(2*k+1))) := by
  have e := ((leading h).comp (positive_map b)).mul_const (a^(2*k+1))
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t w
  have u : 0 < t := w
  simp only [Function.comp_apply]
  field_simp
  rw [mul_pow,mul_assoc]

theorem rescale (h : First p f k) (n : ∑ i, p i = 1) (a : ℝ) :
    Tendsto (fun t : ℝ => (OddLag.wave p f (a*t)).im / t^(2*k+1)) (𝓝[>] 0)
      (𝓝 (scale p f k * a^(2*k+1))) := by
  rcases lt_trichotomy a 0 with b|rfl|b
  · have e := (positive_scale h (neg_pos.mpr b)).neg
    simpa only [neg_mul,OddLag.negative,Complex.conj_im,neg_div,neg_neg,pow_succ _ (2*k),
      pow_mul,neg_sq,mul_neg] using e
  · simp only [zero_mul,OddLag.zero n,Complex.one_im,zero_div,zero_pow (Nat.succ_ne_zero _),
      mul_zero]
    exact tendsto_const_nhds
  exact positive_scale h b

theorem wave_limit (f : X → ℝ) (n : ∑ i, p i = 1) (a : ℝ) :
    Tendsto (fun t : ℝ => OddLag.wave p f (a*t)) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun t : ℝ => OddLag.wave p f (a*t)) :=
    (OddLag.continuous p f).comp (continuous_const.mul continuous_id)
  simpa [OddLag.zero n] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))

end ClockNetwork.OddPower
