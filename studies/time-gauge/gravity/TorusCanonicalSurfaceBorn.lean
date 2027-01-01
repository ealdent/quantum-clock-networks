import TorusCanonicalSurfaceTransfer

/-! # Born probabilities at both signed outputs on the nonlinear orbit -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

open Pair.Sample (ev)
variable {P : Apparatus ρ w D} {N : ℝ → ℕ} {b : Trial}

/-- A fixed instrument on the actual propagated, compensated physical input. -/
def probability (P : Apparatus ρ w D) (b : Trial) (n : ℕ) (h : ℝ) (β : ScaleTT.Frame)
    (t : Reading a) (x : Fock.Space) (r : ℝ) (bit : Bool) : ℝ :=
  ev (P.launched h β t x) (effect P b n h r (if bit then 1 else 0))

theorem probability_eq (P : Apparatus ρ w D) (b : Trial) (n : ℕ) (h : ℝ)
    (β : ScaleTT.Frame) (t : Reading a) (x : Fock.Space) (r : ℝ) (bit : Bool) :
    probability P b n h β t x r bit = ‖port P b n h r bit (P.launched h β t x)‖^2 :=
  born P b n h r _ bit

private theorem bit_le {d : Bool → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hd : d false ^ 2 + d true ^ 2 = M ^ 2) (bit : Bool) : d bit ≤ M := by
  cases bit <;> nlinarith [sq_nonneg (d false),sq_nonneg (d true)]

private theorem square_bound {x y : ↥neutral} {L : ℝ} (hL : 0 < L) (hx : ‖x‖ ≤ L)
    (hy : ‖y‖ ≤ L) (he : ‖x-y‖ < ε / (2 * L)) : |‖x‖^2 - ‖y‖^2| < ε := by
  rw [sq_sub_sq,abs_mul,mul_comm,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith : ‖x‖ + ‖y‖ ≤ 2 * L)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < 2 * L)).mp he)

theorem Calibrated.born (hc : Calibrated P N b)
    (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ r : ℝ, |r| ≤ C → ∀ bit : Bool,
      |probability P b (N h) h β t x r bit - ‖b.target r bit x‖^2| < ε := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let L := |M| + 1
  have hl : 0 < L := by unfold L; positivity
  filter_upwards [hc.outputs C hK (div_pos he (show 0 < 2 * L by positivity))]
    with h hh β hm t x hx r hr bit
  have hxl : ‖x‖ ≤ L := (hM x hx).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  have h₁ := bit_le (d := fun b' => ‖port P b (N h) h r b' (P.launched h β t x)‖)
    (norm_nonneg _) (complete P b (N h) h r (P.launched h β t x)) bit
  have h₂ := bit_le (d := fun b' => ‖b.target r b' (Fock.flow (elapsed s c t) x)‖)
    (norm_nonneg _) (b.target_complete r (Fock.flow (elapsed s c t) x)) bit
  rw [P.launched_norm] at h₁
  rw [free_norm] at h₂
  have hy := square_bound hl (h₁.trans hxl)
    (((compareAt P h β t).norm_map _).le.trans (h₂.trans hxl)) (hh β hm t x hx r hr bit)
  rw [LinearIsometry.norm_map,b.target_sq,free_norm,← b.target_sq] at hy
  rw [probability_eq]
  exact hy

theorem Calibrated.chance (hc : Calibrated P N b)
    (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ r : ℝ, |r| ≤ C →
      |probability P b (N h) h β t x r true -
        ADM.Slice.GraphFlux.chance b.admissible x b.index b.test.T b.test.F r| < ε := by
  filter_upwards [hc.born C hK he] with h hh β hm t x hx r hr
  rw [← b.yes]
  exact hh β hm t x hx r hr true

#print axioms probability_eq
#print axioms Calibrated.born
#print axioms Calibrated.chance
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
