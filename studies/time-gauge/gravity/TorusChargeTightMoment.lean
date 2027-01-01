import TorusChargeTightWeight

/-! # Expected occupation budgets and the classical constraint -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {α : Labels} {ψ : ℝ → ↥neutral}
variable {w : AllMode → ℝ} {B δ : ℝ}

namespace Charge

/-- Finite partial sums of the expected scaled weight are bounded by B. -/
def MeanBound (w : AllMode → ℝ) (x : Space) (h B : ℝ) : Prop :=
  ∀ E : Finset AllOcc, ∑ μ ∈ E, budget w (h,μ) * ‖x μ‖^2 ≤ B

theorem MeanBound.nonneg {x : Space} {h : ℝ} (hb : MeanBound w x h B) : 0 ≤ B := by
  simpa only [Finset.sum_empty] using hb ∅

theorem MeanBound.of_hasSum {x : Space} {h : ℝ} (hh : 0 ≤ h) (hw : ∀ i, 0 ≤ w i)
    (hm : HasSum (fun μ => budget w (h,μ) * ‖x μ‖^2) B) : MeanBound w x h B := by
  intro E
  refine (hm.summable.sum_le_tsum E ?_).trans_eq hm.tsum_eq
  intro μ _
  rw [budget_eq]
  exact mul_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg hh (Nat.cast_nonneg _)) (hw i)) (sq_nonneg _)

theorem MeanBound.of_cap {x : Space} {h : ℝ} (hu : ‖x‖ = 1) (hB : 0 ≤ B)
    (hc : ∀ μ, x μ ≠ 0 → budget w (h,μ) ≤ B) : MeanBound w x h B := by
  intro E
  have hm := Occupation.fock_mass x
  have hi := (hm.summable.sum_le_tsum E (fun _ _ => sq_nonneg _)).trans_eq hm.tsum_eq
  rw [hu,one_pow] at hi
  refine le_trans ?_ (mul_le_of_le_one_right hB hi)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro μ _
  by_cases hz : x μ = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (hc μ hz) (sq_nonneg _)

/-- The first absolute wavevector moment on omitted sites only. -/
def tailWeight (S : Finset Site) : AllMode → ℝ :=
  Sum.elim (fun _ => 0) fun a => if a.1 ∈ S then 0 else wave a.1

theorem outside_le_tail (S : Finset Site) (j : I) (p : ℝ × AllOcc) (hh : 0 ≤ p.1) :
    |outside S j p| ≤ budget (tailWeight S) p := by
  have hw (i : AllMode) : 0 ≤ tailWeight S i := by
    rcases i with g|⟨a,b⟩
    · exact le_rfl
    by_cases ha : a ∈ S
    · simp [tailWeight,ha]
    simpa [tailWeight,ha] using (wave_pos a).le
  rw [← one_mul |outside S j p|]
  exact outside_le_budget hw zero_le_one
    (fun a ha b => by simp [tailWeight,ha]) j p hh

/-- An expectation bound even along a subsequence supplies a set of
non-vanishing occupation probability below every strictly larger cap. -/
theorem frequent_budget (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hm : ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound w (ψ h).val h B)
    {A : ℝ} (ha : B < A) : ∃ᶠ p in occupationLaw ψ, budget w p ≤ A := by
  classical
  obtain ⟨_,h₀⟩ := hm.exists
  have hA := h₀.nonneg.trans_lt ha
  let η := ((A-B)/2)/A
  have hη : 0 < η := div_pos (half_pos (sub_pos.mpr ha)) hA
  have he : A*η = (A-B)/2 := mul_div_cancel₀ _ hA.ne'
  by_contra hn
  rw [not_frequently,eventually_probability] at hn
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hb,hh,hs⟩ := (hm.and_eventually (ht.and (hn η hη))).exists
  have hl : A * ‖(ψ h).val‖^2 ≤ A*η+B := by
    apply le_of_tendsto' ((Occupation.fock_mass (ψ h).val).const_mul A)
    intro E
    let P := fun μ : AllOcc => budget w (h,μ) ≤ A
    rw [← Finset.sum_filter_add_sum_filter_not E P,mul_add]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (hs _ fun μ hμ =>
        not_not.mpr (Finset.mem_filter.mp hμ).2) hA.le
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) (hb _)
    exact fun μ hμ => mul_le_mul_of_nonneg_right
      (lt_of_not_ge (Finset.mem_filter.mp hμ).2).le (sq_nonneg _)
  rw [Submodule.norm_coe,hu h hh,one_pow,mul_one,he] at hl
  linarith

/-- Any observable converging in occupation probability and bounded above
by the scaled weight inherits the same upper bound in the limit. -/
theorem limit_le_mean (hu : ∀ h > 0, ‖ψ h‖ = 1)
    (hm : ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound w (ψ h).val h B)
    {f : ℝ × AllOcc → ℝ} {x : ℝ} (ht : Tendsto f (occupationLaw ψ) (𝓝 x))
    (he : ∀ᶠ p in occupationLaw ψ, f p ≤ budget w p) : x ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact le_of_tendsto_of_frequently ht
    (((frequent_budget hu hm (lt_add_of_pos_right B hε)).and_eventually he).mono
      fun _ h => h.2.trans h.1)

end Charge

open Charge

/-- Every nonnegative occupation weight with bounded mean passes to the
classical intensities as an upper bound, without asserting convergence of means. -/
theorem Localized.classical_moment (hp : Localized α ψ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound w (ψ h).val h B) :
    ∃ b ≤ B, HasSum (fun i => ‖α i‖^2 * w i) b := by
  have hf (F : Finset AllMode) : ∑ i ∈ F, ‖α i‖^2 * w i ≤ B := by
    apply limit_le_mean hp.unit hm
      (tendsto_finset_sum F fun i _ => (hp.occupation_limit i).mul_const (w i))
    filter_upwards [positive ψ] with p hh
    rw [budget_eq]
    have he : ∑ i ∈ F, p.1 * (p.2.count i : ℝ) * w i =
        ∑ i ∈ F ∩ p.2.toFinset, p.1 * (p.2.count i : ℝ) * w i := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun i hi hn => ?_
      have hz : i ∉ p.2 := fun h => hn (Finset.mem_inter.mpr ⟨hi,Multiset.mem_toFinset.mpr h⟩)
      simp [Multiset.count_eq_zero_of_notMem hz]
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ =>
      mul_nonneg (mul_nonneg hh.le (Nat.cast_nonneg _)) (hw i)
  have hs := summable_of_sum_le (fun i => mul_nonneg (sq_nonneg _) (hw i)) hf
  exact ⟨_,hs.tsum_le_of_sum_le hf,hs.hasSum⟩

theorem Localized.drift_le_of_tail_bound (hp : Localized α ψ) {S : Finset Site}
    (hm : ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound (tailWeight S) (ψ h).val h B) (j : I) :
    |drift α S j| ≤ B := by
  have ht := (hp.outside_limit S j).abs
  rw [abs_neg] at ht
  apply limit_le_mean hp.unit hm ht
  filter_upwards [positive ψ] with p hh using outside_le_tail S j p hh.le

/-- Uniformly small expected absolute first-moment tails suffice. -/
theorem Localized.balanced_of_first_moment_tight (hp : Localized α ψ)
    (ht : ∀ ε > 0, ∀ᶠ S in (atTop : Filter (Finset Site)),
      ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound (tailWeight S) (ψ h).val h ε) : Balanced α := by
  intro j
  change Tendsto (fun S : Finset Site => ∑ a ∈ S, paired α j a) atTop (𝓝 0)
  simp_rw [← drift_eq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht _ (half_pos hε)] with S hs
  rw [Real.dist_eq,sub_zero]
  exact (hp.drift_le_of_tail_bound hs j).trans_lt (half_lt_self hε)

/-- A non-vanishing probability of a bounded superlinear budget suffices.
Neither an upper bound on its mean nor control of the shear counts is needed. -/
theorem Localized.balanced_of_frequent_budget (hp : Localized α ψ)
    (hw : Superlinear w) (hb : ∃ᶠ p in occupationLaw ψ, budget w p ≤ B) : Balanced α := by
  refine hp.balanced_of_frequent fun j r hr => ?_
  let M := (|B|+1)/r
  have hM : 0 < M := by dsimp [M]; positivity
  have hc : B ≤ M*r := by
    rw [show M*r = |B|+1 from div_mul_cancel₀ _ hr.ne']
    exact (le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)
  have hf := eventually_cofinite.mp (hw.2 M hM)
  filter_upwards [eventually_ge_atTop hf.toFinset] with S hs
  have hdom : ∀ a ∉ S, ∀ b : Bool, M * wave a ≤ w (.inr (a,b)) := by
    intro a ha
    by_contra hn
    exact ha (hs (hf.mem_toFinset.mpr hn))
  refine (hb.and_eventually (positive ψ)).mono fun p hh => ?_
  exact le_of_mul_le_mul_left
    ((outside_le_budget hw.1 hM.le hdom j p hh.2.le).trans (hh.1.trans hc)) hM

/-- If the classical label fails balance, every superlinear budget must
diverge in occupation probability. -/
theorem Localized.budget_diverges (hp : Localized α ψ) (hn : ¬ Balanced α)
    (hw : Superlinear w) : Tendsto (budget w) (occupationLaw ψ) atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  by_contra he
  exact hn (hp.balanced_of_frequent_budget hw
    ((not_eventually.mp he).mono fun _ h => (lt_of_not_ge h).le))

theorem Localized.balanced_of_superlinear_mean (hp : Localized α ψ) (hw : Superlinear w)
    (hm : ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound w (ψ h).val h B) : Balanced α :=
  hp.balanced_of_frequent_budget hw (frequent_budget hp.unit hm (lt_add_one B))

/-- Explicit finite-section bound, with no loss in the expectation constant. -/
theorem Localized.drift_le_of_moment_bound (hp : Localized α ψ) (hδ : 0 ≤ δ)
    (hm : ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound (powerWeight δ) (ψ h).val h B)
    {R : ℝ} (hR : 0 ≤ R) {S : Finset Site} (hs : Charge.ball R ⊆ S) (j : I) :
    R^δ * |drift α S j| ≤ B := by
  have ht := (hp.outside_limit S j).abs.const_mul (R^δ)
  rw [abs_neg] at ht
  apply limit_le_mean hp.unit hm ht
  filter_upwards [positive ψ] with p hh using outside_power hR hδ hs j p hh.le

/-- Bounded expected h times the (1+δ)-moment, even along a subsequence. -/
theorem Localized.balanced_of_frequent_moment_bound (hp : Localized α ψ) (hδ : 0 < δ)
    (hm : ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound (powerWeight δ) (ψ h).val h B) :
    Balanced α := hp.balanced_of_superlinear_mean (superlinear_power hδ) hm

theorem Localized.balanced_of_moment_bound (hp : Localized α ψ) (hδ : 0 < δ)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), MeanBound (powerWeight δ) (ψ h).val h B) :
    Balanced α := hp.balanced_of_frequent_moment_bound hδ hm.frequently

#print axioms Charge.MeanBound.of_cap
#print axioms Charge.MeanBound.of_hasSum
#print axioms Charge.outside_le_tail
#print axioms Localized.classical_moment
#print axioms Localized.drift_le_of_tail_bound
#print axioms Localized.balanced_of_first_moment_tight
#print axioms Charge.frequent_budget
#print axioms Charge.limit_le_mean
#print axioms Localized.balanced_of_frequent_budget
#print axioms Localized.budget_diverges
#print axioms Localized.balanced_of_superlinear_mean
#print axioms Localized.drift_le_of_moment_bound
#print axioms Localized.balanced_of_frequent_moment_bound
#print axioms Localized.balanced_of_moment_bound

end ADM.Quantum.AntiWick.Infinite.Packet
