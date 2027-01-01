import TorusChargeCostMean
import TorusChargeCostNull

/-! # Rigidity of the expected massless stress -/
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


/-- Ordinary real expectations with occupation probabilities. -/
def expectation (f : AllOcc → ℝ) (x : Space) := ∑' μ, f μ * ‖x μ‖^2

theorem L1At.mean {f : AllOcc → ℝ} {x : Space} {c ε : ℝ} (hl : L1At f x c ε)
    (hu : ‖x‖ = 1) :
    HasSum (fun μ => f μ * ‖x μ‖^2) (expectation f x) ∧ |expectation f x - c| ≤ ε := by
  have ha := summable_of_sum_le (f:=fun μ => |f μ - c| * ‖x μ‖^2)
    (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) hl
  have hs : Summable (fun μ => (f μ - c) * ‖x μ‖^2) := by
    exact Summable.of_norm_bounded ha (fun μ => by simp)
  have ht := (Occupation.fock_mass x).mul_left c
  rw [hu,one_pow,mul_one] at ht
  have hf := (hs.hasSum.add ht).congr_fun (g:=fun μ => f μ * ‖x μ‖^2)
    (fun μ => by ring)
  refine ⟨hf.summable.hasSum,?_⟩
  unfold expectation
  rw [hf.tsum_eq, add_sub_cancel_right]
  apply le_of_tendsto' hs.hasSum.abs
  intro F
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa [abs_mul] using hl F)

theorem mean_limit (hp : Localized α ψ) (hc : Within ψ (minimum α)) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), Summable (fun μ => budget freq (h,μ) * ‖(ψ h).val μ‖^2)) ∧
    Tendsto (fun h => expectation (fun μ => budget freq (h,μ)) (ψ h).val)
      (𝓝[>] 0) (𝓝 (minimum α)) := by
  constructor
  · filter_upwards [cost_L1 hp hc zero_lt_one,self_mem_nhdsWithin] with h hl hh
    exact (hl.mean (hp.unit h hh)).1.summable
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [cost_L1 hp hc (half_pos hε),self_mem_nhdsWithin] with h hl hh
  rw [Real.dist_eq]
  exact (hl.mean (hp.unit h hh)).2.trans_lt (half_lt_self hε)

theorem dominated_step {x : Space} {a η M c : ℝ} {f B : AllOcc → ℝ}
    (hu : ‖x‖ = 1) (ha : 0 < a) (hM : 0 ≤ M)
    (hl : L1At B x M a) (hb : ∀ μ, |f μ| ≤ B μ)
    (he : ∀ E : Finset AllOcc, (∀ μ ∈ E, ¬ dist (f μ) c < a) → (∑ μ ∈ E, ‖x μ‖^2) ≤ η) :
    L1At f x c (a + (a + (M + |c|) * η)) := by
  intro E
  let P := fun μ => dist (f μ) c < a
  rw [← Finset.sum_filter_add_sum_filter_not E P]
  apply add_le_add
  · have hi := Occupation.fock_mass x
    have hm := (hi.summable.sum_le_tsum (E.filter P)
      (fun μ _ => sq_nonneg _)).trans_eq hi.tsum_eq
    rw [hu,one_pow] at hm
    refine le_trans ?_ (mul_le_of_le_one_right ha.le hm)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ hμ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa [Real.dist_eq] using (show dist (f μ) c < a from (Finset.mem_filter.mp hμ).2).le
  let G := E.filter fun μ => ¬ P μ
  refine le_trans ?_ (add_le_add (hl G) (mul_le_mul_of_nonneg_left
    (he G (fun _ hm => (Finset.mem_filter.mp hm).2)) (show 0 ≤ M + |c| by positivity)))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith only [abs_sub (f μ) c,hb μ,le_abs_self (B μ - M)]

def sections : Filter (Finset Site × ℝ) := atTop.curry (𝓝[>] 0)

/-- Upgrade occupation convergence to absolute-mean convergence for every
test controlled in magnitude by the first frequency cost. -/
theorem dominated_L1 (hp : Localized α ψ) (hc : Within ψ (minimum α))
    {f : Sample → ℝ} {c : ℝ} (hf : Tendsto f (escaping ψ) (𝓝 c))
    (hb : ∀ x, 0 < x.2.1 → |f x| ≤ budget freq x.2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in sections, L1At (fun μ => f (y.1,y.2,μ)) (ψ y.2).val c ε := by
  let M := minimum α
  let a := ε/3
  let η := a / (M + |c| + 1)
  have ha : 0 < a := by unfold a; positivity
  have hM : 0 ≤ M := minimum_nonneg _
  have hη : 0 < η := by unfold η; positivity
  have hs : a + (a + (M + |c|)*η) ≤ ε := by
    have he : η * (M + |c| + 1) = a := div_mul_cancel₀ _ (by positivity)
    linarith [show a = ε/3 from rfl]
  unfold sections
  rw [eventually_curry_iff]
  filter_upwards [escaping_iff.mp (Metric.tendsto_nhds.mp hf a ha)] with F he
  filter_upwards [eventually_probability.mp he η hη,cost_L1 hp hc ha,self_mem_nhdsWithin] with h hh hl hh'
  intro E
  exact (dominated_step (x:=(ψ h).val) (hp.unit h hh') ha hM hl
    (fun μ => hb (F,h,μ) hh') hh E).trans hs

def expected (ψ : ℝ → ↥neutral) (f : Sample → ℝ) (y : Finset Site × ℝ) :=
  expectation (fun μ => f (y.1,y.2,μ)) (ψ y.2).val

theorem dominated_mean (hp : Localized α ψ) (hc : Within ψ (minimum α))
    {f : Sample → ℝ} {c : ℝ} (hf : Tendsto f (escaping ψ) (𝓝 c))
    (hb : ∀ x, 0 < x.2.1 → |f x| ≤ budget freq x.2) :
    (∀ᶠ y in sections, Summable (fun μ => f (y.1,y.2,μ) * ‖(ψ y.2).val μ‖^2)) ∧
    Tendsto (expected ψ f) sections (𝓝 c) := by
  have hh : ∀ᶠ y in sections, 0 < y.2 :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ => self_mem_nhdsWithin)
  constructor
  · filter_upwards [dominated_L1 hp hc hf hb zero_lt_one,hh] with y hl hy
    exact (hl.mean (hp.unit y.2 hy)).1.summable
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [dominated_L1 hp hc hf hb (half_pos hε),hh] with y hl hy
  rw [Real.dist_eq]
  exact (hl.mean (hp.unit y.2 hy)).2.trans_lt (half_lt_self hε)

#print axioms mean_limit
#print axioms dominated_L1
#print axioms dominated_mean

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
