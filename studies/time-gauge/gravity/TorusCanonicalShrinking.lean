import TorusCanonicalShrinkingBin

/-! # Conditional prediction as the display resolution increases -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal Real
open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End neutral)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Pair.Sample (IsPOVM ev)
open Pair.History (Experiment result valid_result record regular_flow uniform_prob
  uniform_window Concentrates BinLaw miss averaged observable_inner mismatch mismatch_meas uniform)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c a h ε C D N r l x : ℝ} {u : Atlas s c} (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (w : Window u a) {n : ℝ → ℕ}

variable {v : ℝ → ↥neutral} {E : (h : ℝ) → Fin (n h) → End}
  {d : (h : ℝ) → Fin (n h) → ℝ} {μ : Measure ℝ}
  {keep : (h : ℝ) → Fin (n h) → Prop} {g : ℝ → ℝ} {B : Set ℝ}


variable {N r : ℝ → ℝ}

/-- Resolve a continuously varying signal from the same quantum record,
shrinking the display bin at the same time as the quantum parameter. Only
the marginal flag and the tail of the clock are calibrated. -/
theorem flag_simultaneous (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hk : TracksFlag β ρ w v E keep g) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, TailAt β ρ w v E d h (N h) C D)
    (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hr : Tendsto r (𝓝[>] (0:ℝ)) (𝓝 0))
    (hnr : Tendsto (fun h => Real.sqrt (N h) * r h) (𝓝[>] (0:ℝ)) atTop)
    (hx : |x| < a) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, 0 < selected β ρ w v E (Pair.History.uniform a) h
      (outputs d (Icc (x-r h) (x+r h)) h)) ∧
    Tendsto (fun h => flag_given β ρ w v E d keep (Pair.History.uniform a)
      (Icc (x-r h) (x+r h)) h) (𝓝[>] (0:ℝ)) (𝓝 (g x)) := by
  refine flag_moving β ρ w (l:=fun h => x-r h) (r:=fun h => x+r h)
    he hv hk hC hD ht hN ?_ ?_ ?_
  · simpa only [add_zero,sub_zero,sub_self] using (hr.const_add x).sub (hr.const_sub x)
  · refine (hnr.const_mul_atTop (by norm_num : (0:ℝ) < 2)).congr' ?_
    exact Eventually.of_forall fun _ => by ring
  filter_upwards [hr.eventually_lt_const (sub_pos.mpr hx),
    hnr.eventually (eventually_gt_atTop 0)] with h ha hp
  have hpos := pos_of_mul_pos_right hp (Real.sqrt_nonneg _)
  exact ⟨by linarith [neg_le_abs x],by linarith [le_abs_self x], by linarith,by linarith⟩

#print axioms flag_simultaneous

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
