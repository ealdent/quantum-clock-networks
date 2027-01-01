import SplitCapBase
import SplitGaussianWindow
import SplitMoment

/-! # Microscopic and long-window laws for the constructed finite ADM groups -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


theorem moments {f : R} (hf : f ≠ 0) :
    Recovery.Moments (Recovery.rescale speed (normalCut f)) (variance f) := by
  have hm := Moment.normalized_moments hf
  refine ⟨hm.positive,Recovery.symmetric_rescale (symmetric f) speed,?_,?_⟩
  · intro u v
    refine (hm.second u v).congr' ?_
    filter_upwards [power_eq f 2 v] with j hj
    rw [sq,sq] at hj
    exact congrArg (Grid.gram u) hj.symm
  intro u
  obtain ⟨C,hC⟩ := hm.fourth u
  refine ⟨C,?_⟩
  filter_upwards [power_eq f 2 u,hC] with j hj hk
  rw [sq,sq] at hj
  rwa [hj]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : CellPoly → H} {v : H} {f : R} {τ : ℕ → ℝ} {t : ℝ}


theorem matrix_element (hJ : Recovery.Realizes J) (f : R) (e : ℕ → ℝ)
    (hτ : Tendsto τ atTop (𝓝 t)) {p q : ℕ → H} {x y : H}
    (hx : Tendsto p atTop (𝓝 x)) (hy : Tendsto q atTop (𝓝 y)) :
    Tendsto (fun j => Recovery.phase (e j) (τ j/speed j) *
        ⟪p j,evolution J f e j (τ j/speed j) (q j)⟫_ℂ) atTop
      (𝓝 ((Real.exp (-variance f*t^2/2):ℂ) * ⟪x,y⟫_ℂ)) :=
  (generates hJ f e).gaussian_moving hJ (symmetric f) Moment.speed_pos (gaussian f) hτ hx hy

theorem compact_matrix (hJ : Recovery.Realizes J) (f : R) (e : ℕ → ℝ)
    {K : Set (ℝ × H × H)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j (w : ℝ × H × H) => Recovery.phase (e j) (w.1/speed j) *
      ⟪w.2.1,evolution J f e j (w.1/speed j) w.2.2⟫_ℂ)
      (fun w => (Real.exp (-variance f*w.1^2/2):ℂ) * ⟪w.2.1,w.2.2⟫_ℂ) atTop K :=
  (generates hJ f e).gaussian_joint hJ (symmetric f) Moment.speed_pos (gaussian f) hK

theorem survival (hJ : Recovery.Realizes J) (f : R) (e : ℕ → ℝ)
    (hτ : Tendsto τ atTop (𝓝 t)) (hv : ‖v‖ = 1) :
    Tendsto (fun j => ‖⟪v,evolution J f e j (τ j/speed j) v⟫_ℂ‖^2) atTop
      (𝓝 (Real.exp (-variance f*t^2))) :=
  (generates hJ f e).gaussian_survival hJ (symmetric f) Moment.speed_pos (gaussian f) hτ hv

theorem compact_survival (hJ : Recovery.Realizes J) (f : R) (e : ℕ → ℝ)
    (hv : ‖v‖ = 1) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j t => ‖⟪v,evolution J f e j (t/speed j) v⟫_ℂ‖^2)
      (fun t => Real.exp (-variance f*t^2)) atTop K :=
  (generates hJ f e).gaussian_survival_uniform hJ (symmetric f) Moment.speed_pos (gaussian f) hv hK

theorem uniform_decay (hJ : Recovery.Realizes J) (hf : f ≠ 0) (e : ℕ → ℝ)
    {K : Set H} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∀ᶠ j in atTop, ∀ a b : ℝ, L ≤ (b-a)*speed j →
      ∀ v ∈ K, ∀ y : H, Recovery.window (evolution J f e j) v y a b ≤ ε * ‖y‖^2 :=
  (generates hJ f e).window_uniform hJ (symmetric f) Moment.speed_pos (gaussian f)
    (Moment.variance_pos hf) hK hε

theorem probability_decay (hJ : Recovery.Realizes J) (hf : f ≠ 0) (e : ℕ → ℝ)
    (v : H) {y : ℕ → H} {C : ℝ} (hy : ∀ j, ‖y j‖ ≤ C)
    {a b : ℕ → ℝ} (hl : Tendsto (fun j => (b j-a j)*speed j) atTop atTop) :
    Tendsto (fun j => Recovery.window (evolution J f e j) v (y j) (a j) (b j)) atTop (𝓝 0) :=
  (generates hJ f e).window_collapse hJ (symmetric f) Moment.speed_pos (gaussian f)
    (Moment.variance_pos hf) v hy hl

theorem weighted_decay (hJ : Recovery.Realizes J) (hf : f ≠ 0) (e : ℕ → ℝ)
    (v : H) {α : ℕ → ℝ → ℂ} (hm : ∀ j, Measurable (α j)) (hn : ∀ j t, ‖α j t‖ ≤ 1)
    {a b : ℕ → ℝ} (hl : Tendsto (fun j => (b j-a j)*speed j) atTop atTop) :
    Tendsto (fun j => Recovery.coherent_mean (evolution J f e j) v (a j) (b j) (α j))
      atTop (𝓝 0) :=
  (generates hJ f e).coherent_collapse hJ (symmetric f) Moment.speed_pos (gaussian f)
    (Moment.variance_pos hf) v hm hn hl

open MeasureTheory Set

theorem no_projective_limit (hJ : Recovery.Realizes J) (hf : f ≠ 0) (e : ℕ → ℝ)
    {x : ℕ → H} (hx : ∀ j, ‖x j‖ = 1) {a b : ℝ} (hab : a < b) {L : ℝ → H}
    (hn : ∀ t ∈ Ioo a b, ‖L t‖ = 1) (hc : ContinuousOn L (Ioo a b)) :
    ¬ (∀ᵐ t : ℝ, t ∈ Ioo a b →
      Tendsto (fun j => ‖⟪L t,evolution J f e j t (x j)⟫_ℂ‖^2) atTop (𝓝 1)) :=
  (generates hJ f e).no_projective_limit hJ (converges f) (moments hf)
    Moment.speed_top hx hab hn hc

#print axioms moments
#print axioms matrix_element
#print axioms compact_matrix
#print axioms survival
#print axioms compact_survival
#print axioms uniform_decay
#print axioms probability_decay
#print axioms weighted_decay
#print axioms no_projective_limit
end ADM.Split.Finite
