import SliceInterferencePhase
import SliceInterferenceFuse

/-! # Information beyond all diagonal Einstein readouts -/
noncomputable section
namespace ADM.Slice.Interference
open Filter Set MeasureTheory Shift Pair
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ξ ζ : H} {d r s t σ τ : ℝ}

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Quantum.Motion.Moving (Segment)
open Signal (segment)

variable {b₀ c a T ε p : ℝ} {u : Atlas b₀ c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

/-- A common free translation never changes the interference statistic. -/
theorem fringe_time (d t : ℝ) (ψ : H) :
    (⟪U t ψ,fringe d (U t ψ)⟫_ℂ).re = (⟪ψ,fringe d ψ⟫_ℂ).re := by
  rw [fringe_mean,fringe_mean,← U_add d t,add_comm d t,U_add t d,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map]

/-- All components are diagonal at every time, even outside the
interval where the exact translation formula is used. -/
theorem metric_diagonal (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)
    (t : ℝ) (x : X) (i k : TiltIndex) :
    Diagonal (Family.tensor b q hT t x i k) ∧
      Diagonal (tiltMatrix (Family.spacetime b q hT t x) i k) := by
  constructor
  · exact multiplier_diagonal (Fiber.symbol _ (Family.lower_bounds b q hT x) t i k)
  rw [Family.spacetime,Family.field,Fiber.inverse_entry]
  exact multiplier_diagonal (Fiber.symbol _ (Family.upper_bounds b q hT x) t i k)

theorem clock_ensemble (q : Launch u a j p T ε γ)
    (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) (hn : ‖ξ‖ = 1)
    (hσ : σ^2 = 1) (t : ℝ) :
    Family.probability q (state d ξ σ) t =
      (Family.probability q ξ t + Family.probability q (U d ξ) t)/2 := by
  have hm : Diagonal (Family.shear q t) := view_diagonal t _ _ _
  rw [Family.probability_eq,Family.probability_eq,Family.probability_eq,
    state_norm hd hξ hn hσ,LinearIsometryEquiv.norm_map,hn,
    diagonal_mean hd hξ hσ hm]
  simp only [div_eq_mul_inv,Complex.mul_re,Complex.add_re,Complex.inv_re,
    Complex.add_im,Complex.inv_im]
  norm_num [Complex.normSq_apply]
  ring

theorem clock_rate (q : Launch u a j p T ε γ) (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hn : ‖ξ‖ = 1) (hσ : σ^2 = 1)
    (hr : |r| ≤ T/4) (ht : |t| ≤ T/4) (hrt : r ≤ t) :
    Quantum.Motion.Readout.speed u a j p * (t-r) ≤
      Family.probability q (state d ξ σ) t - Family.probability q (state d ξ σ) r :=
  Family.probability_rate q (state_norm hd hξ hn hσ) (centered hd hT hξ σ) hr ht hrt

theorem experiment (q : Launch u a j p T ε γ) :
    ∃ (d : ℝ) (ξ : H), 0 < d ∧ d/2 + d ≤ T/8 ∧ ‖ξ‖ = 1 ∧ Supported (Icc 0 (d/2)) ξ ∧
      let x := state d ξ 1
      let y := state d ξ (-1)
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x,y⟫_ℂ = 0 ∧
      Supported (Family.center T) x ∧ Supported (Family.center T) y ∧
      (∀ A : Op H, Diagonal A → ⟪x,A x⟫_ℂ = ⟪y,A y⟫_ℂ) ∧
      (∀ t, Family.probability q x t = Family.probability q y t) ∧
      (∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → r ≤ t →
        Quantum.Motion.Readout.speed u a j p * (t-r) ≤
          Family.probability q x t - Family.probability q x r) ∧
      (∀ t, (⟪U t x, fringe d (U t x)⟫_ℂ).re = 3/4 ∧
        (⟪U t y, fringe d (U t y)⟫_ℂ).re = 1/4) ∧
      IsSelfAdjoint (fuse d) ∧ fuse d * fuse d = fuse d ∧ fuse d x = x ∧ fuse d y = 0 := by
  let d := T/16
  have hd : 0 < d := div_pos q.duration (by norm_num)
  have hT : d/2 + d ≤ T/8 := by unfold d; linarith [q.duration]
  obtain ⟨ξ,hn,hξ⟩ := exists_localized (half_pos hd)
  have hp : (1:ℝ)^2 = 1 := by norm_num
  have hm : (-1:ℝ)^2 = 1 := by norm_num
  refine ⟨d,ξ,hd,hT,hn,hξ,state_norm hd hξ hn hp,state_norm hd hξ hn hm,orthogonal hd hξ hn,
    centered hd hT hξ 1,centered hd hT hξ (-1),?_,?_,?_,?_,fuse_self d,fuse_idem hd,
    fuse_split hd hξ⟩
  · exact fun _ h => (diagonal_mean hd hξ hp h).trans (diagonal_mean hd hξ hm h).symm
  · exact fun t => (clock_ensemble q hd hξ hn hp t).trans (clock_ensemble q hd hξ hn hm t).symm
  · exact fun _ _ => clock_rate q hd hT hξ hn hp
  · intro t
    rw [fringe_time,fringe_time]
    exact ⟨(fringe_split hd hξ hn).1,(fringe_split hd hξ hn).2.1⟩

#print axioms fringe_time
#print axioms metric_diagonal
#print axioms clock_ensemble
#print axioms clock_rate
#print axioms experiment

end ADM.Slice.Interference
