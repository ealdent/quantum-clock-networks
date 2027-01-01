import TorusCanonicalCausalContrast
import TorusCanonicalProtocolBounds

/-! # Probability of a simultaneous accurate clock record and order port -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Spectrum (ArrayClock Protocol displacement_pos)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {τ : ℝ} {p₀ : Profile τ} {b₀ : Slot}
  {L : ArrayClock p₀ b₀ s c a} {R : Protocol P L K} {N : ℝ → ℕ}

open scoped Classical

/-- The *joint* event that the actual display is accurate and the indicated
port occurs, in a single preparation. The port does not use postselection. -/
def success (R : Protocol P L K) (n : ℕ) (p : Profile δ) (q : Profile σ) (b d : Slot)
    (h : ℝ) (β : ScaleTT.Frame) (u₀ : Reading a) (x : Fock.Space) (Q : Question a)
    (i : Fin 2) (e : ℝ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : R.Tape h => ¬ L.bad e u₀ r),
    ev (R.live h β u₀ x) (joint R n p q b d h β u₀ (fun _ => Q) ⟨r,i⟩)

/-- Bound for the joint error. The loss term limits the accuracy of comparing
the real, sequential law to its ideal clock counterpart. -/
def penalty (R : Protocol P L K) (h e : ℝ) : ℝ :=
  20 * Real.exp (-2 * (R.steps h:ℝ) * L.margin e ^ 2) + 41 / R.steps h

theorem Faithful.success_bound {n : ℕ} {h : ℝ} (H : Faithful R n p q b d h)
    {β : ScaleTT.Frame} (hm : Pair.Matched s β) {x : Fock.Space} (hx : x ∈ K)
    (hx1 : ‖x‖ = 1) (u₀ : Reading a) (Q : Question a)
    (hf : Q.fits (R.steps h) (_root_.Metric.closedBall 0 (R.steps h:ℝ)))
    {i : Fin 2} (hQ : Q.chance p q b d s c i = 1)
    (hn : 0 < R.steps h) {e : ℝ} (he : 0 < e) :
    1 - penalty R h e ≤ success R n p q b d h β u₀ x Q i e := by
  let S := Finset.univ.filter (fun r : R.Tape h => ¬ L.bad e u₀ r)
  let f (r : R.Tape h) := ev (R.live h β u₀ x) (joint R n p q b d h β u₀ (fun _ => Q) ⟨r,i⟩)
  have hl : (∑ r ∈ S, R.law h u₀ r) - ∑ r ∈ S, f r ≤ 41 / R.steps h := by
    rw [← Finset.sum_sub_distrib]
    have hg := H β hm x hx hx1 u₀ (fun _ => Q) (fun _ => hf) i
    simp only [hQ,mul_one] at hg
    refine le_trans ?_ (hg.trans (R.loss_bound h hn))
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => abs_nonneg _))
    exact Finset.sum_le_sum fun r _ =>
      (le_abs_self (R.law h u₀ r - f r)).trans_eq (abs_sub_comm _ _)
  have hb : ∑ r ∈ Finset.univ.filter (fun r : R.Tape h => L.bad e u₀ r), R.law h u₀ r ≤
      20 * Real.exp (-2 * (R.steps h:ℝ) * L.margin e ^ 2) := L.ideal_exponential he u₀ hn
  have ht := Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : R.Tape h => L.bad e u₀ r)
    (R.law h u₀)
  rw [R.law_total] at ht
  change 1 - (20 * Real.exp _ + 41 / R.steps h) ≤ ∑ r ∈ S, f r
  unfold S at *
  linarith only [hl,hb,ht]

/-- Two alternative settings of the same experiment, changing only the
second center, with the same error budget for every input and clock offset. -/
theorem Together.success (H : Together R N p q b b) {r t : Reading a}
    {l j : ℝ} {y z : X} (hc : Contrast p q b s c r t l j y z) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ u₀ : Reading a, ∀ e > (0:ℝ),
      1 - penalty R h e ≤ success R (N h) p q b b h β u₀ x (trial r t l j y y) 1 e ∧
      1 - penalty R h e ≤ success R (N h) p q b b h β u₀ x (trial r t l j y z) 0 e := by
  filter_upwards [H.adaptive,R.grows.eventually (eventually_gt_atTop 0),
    (trial r t l j y y).eventually_fits R,(trial r t l j y z).eventually_fits R]
    with h hh hn hi ho β hm x hx hx1 u₀ e he
  have hlow : (trial r t l j y z).chance p q b b s c 0 = 1 := by
    change 1 - (trial r t l j y z).chance p q b b s c 1 = 1
    rw [hc.low,sub_zero]
  exact ⟨hh.success_bound hm hx hx1 u₀ _ hi hc.high hn he,
    hh.success_bound hm hx hx1 u₀ _ ho hlow hn he⟩

/-- In particular e(h) may shrink so long as n(h)e(h)² diverges. -/
theorem penalty_limit (R : Protocol P L K) {e : ℝ → ℝ}
    (he : Tendsto (fun h => (R.steps h:ℝ) * (e h)^2) (𝓝[>] (0:ℝ)) atTop) :
    Tendsto (fun h => penalty R h (e h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h₁ : Tendsto (fun h => -2 * (R.steps h:ℝ) * L.margin (e h)^2)
      (𝓝[>] (0:ℝ)) atBot := by
    have hl : 0 < 2/(20*L.gain)^2 := by have h := L.good; positivity
    refine (tendsto_neg_atTop_atBot.comp (he.const_mul_atTop hl)).congr' ?_
    filter_upwards with h
    simp only [Function.comp_def,ArrayClock.margin]
    ring
  have hn : Tendsto (fun h => (R.steps h:ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp R.grows
  have h₂ := ((Real.tendsto_exp_atBot.comp h₁).const_mul 20).add
    (tendsto_const_nhds.div_atTop hn (a:=(41:ℝ)))
  simpa only [penalty,Function.comp_def,mul_zero,zero_add] using h₂

#print axioms Faithful.success_bound
#print axioms Together.success
#print axioms penalty_limit

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
