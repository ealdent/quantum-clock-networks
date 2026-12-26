import Formal.ClockInterveneOutcomes

/-! Every common measurement turns the excess over the stationary ceiling into a quantitative lower bound on correlations across an uncontrolled boundary or on input disturbance. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {I O L : Type} [Fintype I] [Fintype O]

theorem mean_le [Nonempty I] {f g : I → ℝ} {z : ℝ} (e : ∀ i, f i - g i ≤ z) :
    (∑ i, f i)/(Fintype.card I : ℝ) ≤ (∑ i, g i)/(Fintype.card I : ℝ) + z := by
  have k : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ k,← sum_sub_distrib]
  exact (sum_le_sum (fun i (_ : i ∈ univ) => e i)).trans_eq (by simp [mul_comm])

variable [Fintype A] [Fintype B]

theorem score_close [Nonempty I] (D : Detector A O) (key : I → L) (model : I → O → ℝ)
    {r g : I → Table A} {z : ℝ} (h : ∀ i, Close (r i) (g i) z) :
    score key model (fun i => D.output (r i)) ≤
      score key model (fun i => D.output (g i)) + z := by
  apply mean_le
  intro i
  rw [D.one_hit,D.one_hit]
  exact (abs_le.mp (h i (D.accepted key model i) (D.binary _))).2

variable {m : ℕ} (H K : A → ℝ) (t : ℝ)

def expose (r : Table (A × B)) (q : Question m) :=
  Pulse.operate (Pulse.wave ∘ phase H K t q) r

theorem exposed_state {r : Table (A × B)} (s : State r) (q : Question m) :
    State (expose H K t r q) := Pulse.valid (fun _ => Pulse.wave_unit _) s

theorem uncorrelated_cap {r : Table (A × B)} (s : State r)
    (h : Invariant (fun x => H x + K x) (left r))
    (D : Detector (A × B) O) (model : Question m → O → ℝ) :
    score difference model (fun i => D.output (expose H K t (separate r) i)) ≤ ceiling m := by
  refine bounded _ _ (fun _ => D.valid (exposed_state _ _ _ (separate_state s) _)) ?_
  intro i j d
  have a := blind H K t d h
  unfold drive at a
  rw [expose,expose,separate,Pulse.on_product,Pulse.on_product,a]

/-- Only the controlled marginal has to be stationary. No assumption
about the energy, measurement or internal structure of the rest. -/
theorem correlation_cap [NeZero m] {r : Table (A × B)} (s : State r)
    (h : Invariant (fun x => H x + K x) (left r)) {c : ℝ} (p : Close r (separate r) c)
    (D : Detector (A × B) O) (model : Question m → O → ℝ) :
    score difference model (fun i => D.output (expose H K t r i)) ≤ ceiling m + c := by
  refine (score_close D difference model ?_).trans
    (add_le_add (uncorrelated_cap H K t s h D model) (le_refl c))
  exact fun _ _ b => Pulse.shifted_close p (fun _ => Pulse.wave_unit _) b

/-- Allow a separate error on every implemented setting, measured by
the maximum change of any binary probability. -/
theorem allowance [NeZero m] {r : Table (A × B)} (s : State r)
    (h : Invariant (fun x => H x + K x) (left r)) {c δ : ℝ} (p : Close r (separate r) c)
    (D : Detector (A × B) O) (model : Question m → O → ℝ)
    {f : Question m → Table (A × B)} (e : ∀ i, Close (f i) (expose H K t r i) δ) :
    score difference model (fun i => D.output (f i)) ≤ ceiling m + c + δ :=
  (score_close D difference model e).trans (by
    gcongr
    exact correlation_cap _ _ _ s h p D model)
end Decision

end ClockNetwork.Intervene.Visibility
