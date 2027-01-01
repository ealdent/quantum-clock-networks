import TorusCanonicalProtocolTest

/-! # Joint Born law for a subsequent test chosen from the clock tape -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

open Fock.Pulse (U U_norm U_zero localUnitary)
open Apparatus (mean)
variable (L : ArrayClock p b s c a) {x : Fock.Space} {B : Device}

variable {P L} (R : Protocol P L K)

/-- Estimated and ideal means are unnormalised on each record, so this is
    stable for arbitrarily unlikely records and record-dependent choices. -/
theorem Protocol.adaptive_bound {h : ℝ}
    (hs : L.Steady P K h (R.cutoff h) (R.size h) (R.steps h))
    {β : ScaleTT.Frame} (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (t : Reading a) (M : R.Tape h → End) (g : R.Tape h → ℝ)
    (hn : ∀ r, ‖M r‖ ≤ 1)
    (hg : ∀ r, |ev (R.live h β t x) (M r) - g r| ≤ 1 / displacement (R.steps h)) :
    ∑ r, |ev (Cascade.W (R.kraus h) r (R.live h β t x)) (M r) -
      R.law h t r * g r| ≤ R.loss h := by
  let y := R.live h β t x
  have hy : ‖y‖ = 1 := (R.live_norm h β t x).trans hx1
  have hp := div_pos (by norm_num : (0:ℝ)<2) (displacement_pos (R.steps h))
  have h₁ := Cascade.observed (R.complete h) hy (amp_prob (L.expectation t)) hp.le
    (hs β hm x hx t) (R.steps h) M hn
  rw [show (Fintype.card Chip:ℝ) = 10 by simp [Chip]] at h₁
  have h₂ : ∑ r, |R.law h t r * ev y (M r) - R.law h t r * g r| ≤
      1 / displacement (R.steps h) := by
    calc
      _ ≤ ∑ r, R.law h t r * (1 / displacement (R.steps h)) := by
        apply Finset.sum_le_sum
        intro r _
        rw [← mul_sub,abs_mul,abs_of_nonneg (R.law_nonneg h t r)]
        exact mul_le_mul_of_nonneg_left (hg r) (R.law_nonneg h t r)
      _ = _ := by rw [← Finset.sum_mul,R.law_total,one_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r _ => abs_sub_le _ (R.law h t r * ev y (M r)) _

theorem Protocol.adaptive :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ t : Reading a,
      ∀ B : R.Tape h → Device, (∀ r, ‖B r‖ ≤ 1) → (∀ r, L.scan.Blind (B r)) →
      ∑ r, |ev (Cascade.W (R.kraus h) r (R.live h β t x)) (testBit P h (B r) 0) -
        R.law h t r * prediction s c x (B r) t| ≤ R.loss h := by
  filter_upwards [R.steady,R.clear] with h hs hg β hm x hx hx1 t B hn hb
  apply R.adaptive_bound hs hm hx hx1 t (fun r => testBit P h (B r) 0)
    (fun r => prediction s c x (B r) t)
  · intro r
    rw [testBit,if_pos rfl]
    exact yes_bound ((P.fixed_norm h _).trans (hn r))
  intro r
  rw [test_probability P h (B r) ((R.live_norm h β t x).trans hx1),prediction,← mul_sub,
    add_sub_add_left_eq_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans
    (hg β hm x hx hx1 t _ (hn r) (hb r)).le

#print axioms Protocol.adaptive_bound
#print axioms Protocol.adaptive

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
