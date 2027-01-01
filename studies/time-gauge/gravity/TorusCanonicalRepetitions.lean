import TorusCanonicalClock
import TorusCanonicalLikelihood
import TorusCanonicalTesting

/-! # Matching repetition costs of the eight-outcome experiment -/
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

open Pair.Sample (yes no yes_no yes_sa no_sa yes_pos no_pos ev ev_real IsPOVM)
open scoped BigOperators
variable {A : Finset Site}

variable {ρ w J} {D : Layout J} (P : Apparatus ρ w D) (S : Scan p b)

open Trials (Record empirical risk weight)
variable {read : Estimator a} {n : ℕ}

/-- Applies to any estimator on the ordered data, with any real output. -/
def Guarantees (h : ℝ) (β : ScaleTT.Frame) (n : ℕ)
    (f : Record (Fin 8) n → ℝ) (ε q : ℝ) : Prop :=
  ∀ t : Reading a, risk (S.outcome P h β t) (fun x => ε ≤ dist (f x) t.val) ≤ q

theorem Scan.exponential (hc : c ≠ 0) (hf : S.Nearest s c read) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a,
      ∀ n : ℕ, 0 < n → S.loss P read n h β t ε ≤
        16 * Real.exp (-2*(n:ℝ)*S.tolerance s c a ε ^ 2) := by
  filter_upwards [S.correct P hc hf he] with h hh β hb t n hn
  simpa only [Fintype.card_fin,Nat.cast_ofNat,show (2:ℝ)*8 = 16 by norm_num] using
    (Trials.hoeffding (S.outcome_nonneg P h β t) (S.outcome_total P h β t)
      hn (S.tolerance_pos s a hc he) (bad := miss read n t ε) (hh β hb t n))

theorem Scan.sufficient (hc : c ≠ 0) (hf : S.Nearest s c read) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ (n : ℕ) (q : ℝ), 0 < n → 0 < q →
      2 * S.sensitivity s c a ^ 2 * Real.log (16/q) ≤ (n:ℝ) * ε^2 →
        Guarantees P S h β n (fun x => (read (empirical x)).val) ε q := by
  filter_upwards [S.exponential P hc hf he] with h hh β hb n q hn hq hcost t
  simp only [Real.dist_eq,abs_sub_comm (read _).val t.val]
  refine (hh β hb t n hn).trans ?_
  rw [neg_mul,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
    mul_comm q,← div_le_iff₀ hq,← Real.log_le_iff_le_exp (by positivity)]
  have hs := S.sensitivity_pos s a hc
  rw [Scan.tolerance,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hcost]

theorem Scan.necessary (hc : c ≠ 0) (he : 0 < ε) (hea : ε ≤ a) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ (n : ℕ) (q : ℝ), 0 < q → q ≤ 1/4 → ∀ (f : Record (Fin 8) n → ℝ),
        Guarantees P S h β n f ε q →
        (8 * rangeBound p b)⁻¹ * Real.log (1/q) ≤
          144 * S.outcomeRate s c a ^ 2 * (n:ℝ) * ε^2 := by
  have hl := S.outcomeRate_pos s a hc
  filter_upwards [S.outcome_lipschitz P hc (mul_pos hl he)] with h hh β hb n q hq hq' f hf
  let r : Reading a := ⟨-ε,by rw [abs_neg,abs_of_pos he]; exact hea⟩
  let t : Reading a := ⟨ε,by rw [abs_of_pos he]; exact hea⟩
  have hsep : 2*ε = |t.val-r.val| := by
    change 2*ε = |ε - -ε|
    rw [sub_neg_eq_add,← two_mul,abs_of_pos (by positivity)]
  have hm : 0 < (8 * rangeBound p b)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (range_pos p b))
  have hs := Trials.testing_accuracy (S.outcome_nonneg P h β t) (S.outcome_total P h β t)
    (S.outcome_total P h β r) hm (S.outcome_floor P h β r) (hh β hb t r)
    (show 2*ε ≤ dist t.val r.val by rw [Real.dist_eq,hsep]) hq hq' f (hf t) (hf r)
  rw [← hsep,Fintype.card_fin,Nat.cast_ofNat] at hs
  linarith only [hs]

#print axioms Scan.exponential
#print axioms Scan.sufficient
#print axioms Scan.necessary

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
