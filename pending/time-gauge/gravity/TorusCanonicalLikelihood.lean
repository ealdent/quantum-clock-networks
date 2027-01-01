import TorusCanonicalLikelihoodRate

/-! # Probability margins and asymptotic sensitivity of the actual eight-outcome experiment -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open Smear (Profile)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
open HJ.Flow (hubble)
open Measurement (epoch)
open Pair.Sample (ev yes no ev_real)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {s c a ε δ : ℝ} {u : Atlas s c} {b : Slot} {p : Profile δ}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
variable (P : Apparatus ρ w D) (S : Scan p b)

/-- A common asymptotic modulus for the true nonlinear probabilities. The additive
tolerance need not be proportional to the time separation. -/
theorem Scan.outcome_lipschitz (hc : c ≠ 0) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t r : Reading a, ∀ j, |S.outcome P h β t j - S.outcome P h β r j| ≤
        S.outcomeRate s c a * |t.val-r.val| + ε := by
  let m := (8 * rangeBound p b)⁻¹
  have hm : 0 < m := inv_pos.mpr (mul_pos (by norm_num) (range_pos p b))
  let η := (ε / 2) / m
  have hη : 0 < η := div_pos (half_pos he) hm
  filter_upwards [S.actual_limit P.measurement hc hη] with h hlim β hβ t r j
  obtain ⟨⟨i,k⟩,rfl⟩ := label.surjective j
  rw [S.outcome_gap]
  let D := Real.exp (a-s) / |hubble c|
  let u := S.actual P.measurement h β t i
  let v := S.actual P.measurement h β r i
  let f := S.mean (S.site i) (epoch s c t)
  let g := S.mean (S.site i) (epoch s c r)
  have hu : |u-f| < η := hlim β hβ t i
  have hv : |v-g| < η := hlim β hβ r i
  have hfg : |f-g| ≤ S.phaseRate * (D * |t.val-r.val|) :=
    (S.site_bound _ _ _).trans (mul_le_mul_of_nonneg_left
      (clock_bound s hc t r) S.phaseRate_pos.le)
  have huv : |u-v| ≤ S.phaseRate * (D * |t.val-r.val|) + (η + η) := by
    rw [abs_le]
    exact ⟨by linarith only [(abs_lt.mp hu).1,(abs_lt.mp hv).2,(abs_le.mp hfg).1],
      by linarith only [(abs_lt.mp hu).2,(abs_lt.mp hv).1,(abs_le.mp hfg).2]⟩
  have hcancel : m * (η + η) = ε := by
    unfold η
    rw [mul_add,mul_div_cancel₀ _ hm.ne',add_halves]
  refine (mul_le_mul_of_nonneg_left huv hm.le).trans_eq ?_
  rw [mul_add,hcancel]
  change m * (S.phaseRate * (D * |t.val-r.val|)) + ε = m * (S.phaseRate * D) * |t.val-r.val| + ε
  ring

theorem Scan.likelihood (hc : c ≠ 0) :
    ∃ m L : ℝ, 0 < m ∧ 0 < L ∧
      (∀ h β t j, m ≤ S.outcome P h β t j) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
        ∀ t r : Reading a, ∀ j, |S.outcome P h β t j - S.outcome P h β r j| ≤
          L * |t.val-r.val| + ε :=
  ⟨(8 * rangeBound p b)⁻¹,S.outcomeRate s c a,inv_pos.mpr (mul_pos (by norm_num) (range_pos p b)),
    S.outcomeRate_pos s a hc,S.outcome_floor P,fun _ he => S.outcome_lipschitz P hc he⟩

#print axioms Scan.outcome_floor
#print axioms Scan.outcome_lipschitz
#print axioms Scan.likelihood

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum
