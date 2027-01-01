import GowdyProbeTally

/-! # Endpoint error with linearly many shots at each measured frequency -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048
open ProbabilityTheory Calibration
open scoped ENNReal


variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

/-- The only four random errors relevant to the endpoint estimator. -/
def exceptional (s a t : ℝ) (n : ℕ) (u : ℝ) : Set Data :=
  {x | u ≤ |contrast n (3*n) x - target s a t n|} ∪
  {x | u ≤ |tally (3*n) n x - partialSum (target s a t) n|} ∪
  {x | u ≤ |tally (3*n) (2*n) x - partialSum (target s a t) (2*n)|} ∪
  {x | u ≤ |tally (3*n) (3*n) x - partialSum (target s a t) (3*n)|}

theorem exception_bound {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    (experiment hs ha ht).real (exceptional s a t n u) ≤ 6 * pairPower s a t / u^2 := by
  let E := experiment hs ha ht
  have hm : 0 < 3*n := by omega
  have hp : 0 ≤ pairPower s a t := tsum_nonneg (fun _ => sq_nonneg _)
  have h : Var[contrast n (3*n); E] ≤ 3 * pairPower s a t / 2 :=
    (variance_uniform hs ha ht hm n).trans
      (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 3*n by omega)))
  have h0 := chebyshev ((fresh hs ha ht).contrast_lp n (3*n))
    ((fresh hs ha ht).contrast_mean n hm) h hu
  have hk (k : ℕ) (he : k ≤ 3*n) := chebyshev (tally_lp hs ha ht (3*n) k)
    (tally_mean hs ha ht hm k) (tally_variance hs ha ht hm he) hu
  unfold exceptional
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add h0 (hk n (by omega))))
      (hk (2*n) (by omega)))) (hk (3*n) le_rfl)).trans ?_)
  exact le_of_eq (by ring)

include hs ha ht in
theorem outside {n : ℕ} (hn : 0 < n) (hT : 0 < triple harmonicSum n)
    (hne : t ≠ a) {u : ℝ} (hc : reciprocalRadius (remainder s a t + u) n ≤ |1/a-1/t|/2)
    {x : Data} (hx : x ∉ exceptional s a t n u) :
    dist (endpoints (fun _ => 3*n) n x) (a,t) ≤ radius a t (remainder s a t + u) n := by
  let f := readings (fun _ => 3*n) x
  let g := target s a t
  simp only [exceptional,Set.mem_union,Set.mem_setOf_eq,tally_eq,not_or,not_le] at hx
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := hx
  have h : discrepancy g (model a t) n ≤ remainder s a t :=
    (show Summable (fun i => |g i - model a t i|) from
      (show Summable (fun i => g i - model a t i) from fits hs ha ht).abs).sum_le_tsum _
      (fun _ _ => abs_nonneg _)
  have hd : |f n - model a t n| ≤ remainder s a t + u := by
    rw [add_comm]
    refine (abs_sub_le _ (g n) _).trans (add_le_add h0.le ?_)
    exact (Finset.single_le_sum (f := fun i => |g i - model a t i|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (show n < 3*n by omega))).trans h
  have he : |triple (partialSum f) n - triple (partialSum g) n| ≤ 7*u := by
    change |partialSum f n - partialSum g n| < u at h1
    change |partialSum f (2*n) - partialSum g (2*n)| < u at h2
    change |partialSum f (3*n) - partialSum g (3*n)| < u at h3
    rw [abs_lt] at h1 h2 h3
    rw [abs_le]
    unfold triple
    constructor <;> linarith only [h1,h2,h3]
  have hq : |triple (partialSum f) n - triple (partialSum (model a t)) n| ≤
      7*(remainder s a t + u) := by
    apply (abs_sub_le _ (triple (partialSum g) n) _).trans
    linarith only [he,triple_bound h]
  exact inverse_error ha ht hne (elapsed_from_entry hd) (reciprocal_from_triple hT hq) hc

theorem efficient_risk (hne : t ≠ a) (d : ℕ → ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (hT : 0 < triple harmonicSum n) {u : ℝ} (hu : 0 < u)
    (hc : reciprocalRadius (remainder s a t + u) n ≤ |1/a-1/t|/2) :
    (experiment hs ha ht).real {x | radius a t (remainder s a t + u) n <
      dist (endpoints (fun _ => 3*n) n (shifted d x)) (a,t)} ≤ 6 * pairPower s a t / u^2 := by
  refine (measureReal_mono ?_).trans (exception_bound hs ha ht hn hu)
  intro x hx
  by_contra h
  rw [Set.mem_setOf_eq,offset_free] at hx
  exact (outside hs ha ht hn hT hne hc h).not_gt hx

#print axioms exception_bound
#print axioms outside
#print axioms efficient_risk
end ADM.Gowdy.Operator.Probe
