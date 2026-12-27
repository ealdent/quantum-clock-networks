import Formal.ClockOnsetStability

/-!
Pointwise convergence on an interval suffices. At each fixed
mode budget only finitely many of those points are needed, even
if all frequencies change from one experiment to the next.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
variable {x y : ℝ} {f : ℕ → ℝ → ℝ}

def Quiet (f : ℕ → ℝ → ℝ) (x y : ℝ) :=
  ∀ s ∈ Set.Icc x y, Tendsto (fun n => f n s) atTop (𝓝 0)

theorem Quiet.on_grid (q : Quiet f x y) (A : Finset ℝ)
    (w : ∀ s ∈ A, s ∈ Set.Icc x y) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ A, |f n s| ≤ ε := by
  apply (eventually_all_finset A).mpr
  intro s v
  filter_upwards [Metric.tendsto_nhds.mp (q s (w s v)) ε e] with n d
  simpa only [Real.dist_eq,sub_zero] using d.le

theorem Quiet.bounded (q : Quiet f x y) (j : x < y) {Λ : ℕ → Finset ℝ}
    (a : ∀ n, Limited (Λ n) (f n)) (K : ℕ) (b : ∀ n, (Λ n).card ≤ K) (t : ℝ) :
    Tendsto (fun n => f n t) atTop (𝓝 0) := by
  obtain ⟨A,C,w,_,l,r⟩ := finite_grid K j t
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [q.on_grid A w (show 0 < ε/2/C by positivity)] with n d
  rw [Real.dist_eq,sub_zero]
  refine (r (a n) (b n) (by positivity) d).trans_lt ?_
  rw [mul_div_cancel₀ _ l.ne']
  linarith

theorem Quiet.growth (q : Quiet f x y) (j : x < y) {Λ : ℕ → Finset ℝ}
    (a : ∀ n, Limited (Λ n) (f n)) (t : ℝ) {δ : ℝ} (p : 0 < δ)
    (z : ∀ᶠ n in atTop, δ ≤ |f n t|) : Tendsto (fun n => (Λ n).card) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  obtain ⟨A,C,w,_,l,r⟩ := finite_grid K j t
  filter_upwards [q.on_grid A w (show 0 < δ/2/C by positivity),z] with n d u
  by_contra! h
  have v := (u.trans (r (a n) h.le (by positivity) d))
  rw [mul_div_cancel₀ _ l.ne'] at v
  linarith

end ClockNetwork.Onset
