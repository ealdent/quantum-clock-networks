import GowdyProbeRisk

/-! # Independent frequency blocks reduce the required shot count -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048
open ProbabilityTheory Calibration
open scoped ENNReal


/-- Embed a finite observation by zero-filling all unused entries. -/
def pad (S : Finset Index) (x : S → ℝ) : Data :=
  fun p => if h : p ∈ S then x ⟨p,h⟩ else 0

@[fun_prop] theorem measurable_pad (S : Finset Index) : Measurable (pad S) := by
  refine measurable_pi_lambda _ (fun p => ?_)
  by_cases h : p ∈ S
  · simp only [pad,dif_pos h]
    exact measurable_pi_apply _
  · simp only [pad,dif_neg h]
    exact measurable_const

def block (i m : ℕ) : Finset Index := {i} ×ˢ pairs m

theorem block_disjoint {i j : ℕ} (h : i ≠ j) (m : ℕ) : Disjoint (block i m) (block j m) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [block,Finset.mem_product,Finset.mem_singleton] at hp hq
  exact h (hp.1.symm.trans hq.1)

theorem block_contrast (i m : ℕ) (x : Data) :
    contrast i m (pad (block i m) ((block i m).restrict x)) = contrast i m x := by
  apply finite_contrast
  intro j hj b
  have h : (i,j,b) ∈ block i m := by simp [block,pairs,hj]
  rw [pad,dif_pos h]
  rfl

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

theorem independent_of_components {μ : Measure Data}
    (h : iIndepFun (fun p : Index => fun x : Data => x p) μ) (m : ℕ) :
    Pairwise fun i j => IndepFun (contrast i m) (contrast j m) μ := by
  intro i j hij
  have k := h.indepFun_finset (block i m) (block j m) (block_disjoint hij m)
    (fun _ => measurable_pi_apply _)
  have he (a : ℕ) :
      contrast a m = (contrast a m ∘ pad (block a m)) ∘
        (fun x : Data => fun p : block a m => x p) :=
    funext fun x => (block_contrast a m x).symm
  rw [he i,he j]
  exact k.comp ((measurable_contrast i m).comp (measurable_pad (block i m)))
    ((measurable_contrast j m).comp (measurable_pad (block j m)))

theorem independent (m : ℕ) : Pairwise fun i j =>
    IndepFun (contrast i m) (contrast j m) (experiment hs ha ht) :=
  independent_of_components (iIndepFun_infinitePi (μ := marginal hs ha ht)
    (X := fun _ => id) (fun _ => measurable_id)) m

def tally (m k : ℕ) : Data → ℝ := ∑ i ∈ Finset.range k, contrast i m

theorem tally_eq (m k : ℕ) (x : Data) :
    tally m k x = partialSum (readings (fun _ => m) x) k := by
  rw [tally,Finset.sum_apply]
  rfl

theorem tally_lp (m k : ℕ) : MemLp (tally m k) 2 (experiment hs ha ht) :=
  memLp_finset_sum' _ (fun i _ => (fresh hs ha ht).contrast_lp i m)

theorem tally_mean {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (∫ x, tally m k x ∂experiment hs ha ht) = partialSum (target s a t) k := by
  simp only [tally,Finset.sum_apply]
  rw [integral_finset_sum _ (fun i _ => ((fresh hs ha ht).contrast_lp i m).integrable
    (by norm_num))]
  exact Finset.sum_congr rfl fun i _ => (fresh hs ha ht).contrast_mean i hm

theorem variance_uniform {m : ℕ} (hm : 0 < m) (i : ℕ) :
    Var[contrast i m; experiment hs ha ht] ≤ 3 * pairPower s a t / 2 / m := by
  have hc : coupling s a t i ≤ pairPower s a t :=
    (integrated_pair_summable hs ha ht).le_tsum i (fun _ _ => sq_nonneg _)
  rw [(fresh hs ha ht).contrast_variance i hm]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem tally_variance {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : k ≤ m) :
    Var[tally m k; experiment hs ha ht] ≤ 3 * pairPower s a t / 2 := by
  rw [tally,IndepFun.variance_sum (fun i _ => (fresh hs ha ht).contrast_lp i m)
    (fun _ _ _ _ h => independent hs ha ht m h)]
  apply (Finset.sum_le_sum (fun i _ => variance_uniform hs ha ht hm i)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_div_assoc,
    div_le_iff₀ (by positivity)]
  have hp : 0 ≤ pairPower s a t := tsum_nonneg (fun _ => sq_nonneg _)
  rw [mul_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)

theorem chebyshev {μ : Measure Data} [IsProbabilityMeasure μ] {X : Data → ℝ}
    {b v u : ℝ} (hX : MemLp X 2 μ) (hb : (∫ x, X x ∂μ) = b)
    (hv : Var[X; μ] ≤ v) (hu : 0 < u) :
    μ.real {x | u ≤ |X x - b|} ≤ v/u^2 := by
  have h := meas_ge_le_variance_div_sq hX hu
  rw [hb] at h
  have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at e
  exact e.trans (div_le_div_of_nonneg_right hv (sq_nonneg _))

#print axioms independent
#print axioms tally_mean
#print axioms tally_variance
#print axioms chebyshev
end ADM.Gowdy.Operator.Probe
