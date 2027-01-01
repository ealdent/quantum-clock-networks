import TorusChargeCostEndpoint

/-! # Mean-optimality forces L¹ concentration of the first frequency cost -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


/-- A limsup bound on actual expectations via *all* finite partial sums.
In particular it rules out treating a divergent series as a zero expectation. -/
def Within (ψ : ℝ → ↥neutral) (B : ℝ) :=
  ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), MeanBound freq (ψ h).val h (B + ε)

theorem caps_within (hp : Localized α ψ)
    (hc : ∀ᶠ h in 𝓝[>] (0:ℝ), Caps α h (ψ h)) : Within ψ (minimum α) := by
  intro ε hε
  filter_upwards [hc,self_mem_nhdsWithin] with h hh hh'
  exact MeanBound.of_cap (hp.unit h hh')
    (add_nonneg (minimum_nonneg _) hε.le) (fun μ hμ =>
      (hh μ hμ).2.trans (le_add_of_nonneg_right hε.le))

theorem within_necessary (hp : Localized α ψ) {B : ℝ} (hw : Within ψ B) :
    HasFirst α ∧ minimum α ≤ B := by
  refine ⟨(necessary_mean hp (hw 1 zero_lt_one).frequently).1, ?_⟩
  exact le_of_forall_pos_le_add fun ε hε => (necessary_mean hp (hw ε hε).frequently).2

theorem budget_nonneg (h : ℝ) (hh : 0 < h) (μ : AllOcc) :
    0 ≤ budget freq (h,μ) := by
  rw [budget_eq]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg hh.le (Nat.cast_nonneg _)) (freq_nonneg i)

/-- A uniform bound for all partial sums of absolute deviations. -/
def L1At (f : AllOcc → ℝ) (x : Space) (c ε : ℝ) :=
  ∀ E : Finset AllOcc, (∑ μ ∈ E, |f μ - c| * ‖x μ‖^2) ≤ ε

theorem mean_step {x : Space} {M a η h : ℝ} (hu : ‖x‖ = 1)
    (hh : 0 < h) (hM : 0 ≤ M) (ha : 0 < a)
    (hc : MeanBound freq x h (M + a))
    (hl : ∀ E : Finset AllOcc, (∀ μ ∈ E, ¬ M - a < budget freq (h,μ)) →
      (∑ μ ∈ E, ‖x μ‖^2) ≤ η) :
    L1At (fun μ => budget freq (h,μ)) x M (3*a + 2*M*η) := by
  intro E
  have ht := ((Occupation.fock_mass x).const_mul (2*a - M)).const_add (M+a+2*M*η)
  rw [hu,one_pow,mul_one,show M+a+2*M*η + (2*a-M) = 3*a + 2*M*η by ring] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop E] with G hg
  refine (Finset.sum_le_sum_of_subset_of_nonneg hg (fun μ _ _ =>
    mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans ?_
  let P := fun μ : AllOcc => ¬ M - a < budget freq (h,μ)
  have hsum := mul_le_mul_of_nonneg_left
    (hl (G.filter P) fun μ hm => (Finset.mem_filter.mp hm).2) (by positivity : 0 ≤ 2*M)
  refine le_trans ?_ (add_le_add_right (add_le_add (hc G) hsum) (_ : ℝ))
  rw [Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro μ _
  have hpos := budget_nonneg h hh μ
  have hm : |budget freq (h,μ) - M| ≤
      budget freq (h,μ) + (if P μ then 2*M else 0) + (2*a-M) := by
    unfold P
    split
    · apply abs_le.mpr
      constructor <;> linarith
    rename_i hgt
    have := not_not.mp hgt
    apply abs_le.mpr
    constructor <;> linarith
  refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans_eq ?_
  split <;> ring

theorem cost_L1 (hp : Localized α ψ) (hc : Within ψ (minimum α)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), L1At (fun μ => budget freq (h,μ)) (ψ h).val (minimum α) ε := by
  let M := minimum α
  let a := ε/4
  let η := a / (2*M + 1)
  have hM : 0 ≤ M := minimum_nonneg _
  have ha : 0 < a := by unfold a; positivity
  have hη : 0 < η := by unfold η; positivity
  have hs : 3*a + 2*M*η ≤ ε := by
    have he : η * (2*M + 1) = a := div_mul_cancel₀ _ (by positivity)
    linarith [show a = ε/4 from rfl]
  have hl := eventually_probability.mp (lower hp (sub_lt_self M ha)) η hη
  filter_upwards [hl,hc a ha,self_mem_nhdsWithin] with h hh hu hh'
  intro E
  exact (mean_step (x:=(ψ h).val) (hp.unit h hh') hh' hM ha hu hh E).trans hs

theorem cost_limit (hp : Localized α ψ) (hc : Within ψ (minimum α)) :
    Tendsto (budget freq) (occupationLaw ψ) (𝓝 (minimum α)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_probability]
  intro η hη
  filter_upwards [cost_L1 hp hc (mul_pos hε hη)] with h hl E he
  apply le_of_mul_le_mul_left _ hε
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (hl E)
  intro μ hμ
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa [Real.dist_eq] using le_of_not_gt (he μ hμ)

#print axioms cost_L1
#print axioms cost_limit

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
