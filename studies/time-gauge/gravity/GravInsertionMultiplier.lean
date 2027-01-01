import GravInsertionSynchronized
import GravInsertionOptimal
import GravInsertionWords

/-! # Sharp strong approximation of every admissible joint multiplier

At each polynomial stage the empirical size is selected using only the
canonical insertion. The error bound has a fixed test-dependent factor.
-/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable (u : Interaction) (r : Critical u)

theorem choose_sample (p : Bivariate) (i : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, i < n ∧ dist (budget u r (empirical u n p)) (‖J p‖^2) < δ ∧
      ∀ b : Test u,
        ‖packet u r (multiply u (empirical u n p) b) - J (p * universal u r b)‖^2 ≤
          δ * ‖squarePacket u r b‖ := by
  let K := ‖squarePacket u r (canonical u p)‖
  have hs : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * K) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const K
  obtain ⟨n,hn,hb,hm⟩ := ((eventually_gt_atTop i).and
    ((Metric.tendsto_nhds.mp (optimal u r p) δ hδ).and
      (hs.eventually (gt_mem_nhds hδ)))).exists
  refine ⟨n,hn,hb,fun b => ?_⟩
  refine (uniform_estimate u r (Nat.zero_le i |>.trans_lt hn).ne' p b).trans ?_
  calc
    _ ≤ (n:ℝ)⁻¹ * (K * ‖squarePacket u r b‖) := by
      exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
        (norm_inner_le_norm _ _)) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_of_lt hm) (norm_nonneg _)

/-- All input representatives and the budget use one and the same sequence. -/
theorem Diagonal.optimal_sequence {V : Bivariate → Space} (h : Diagonal V) :
    ∃ (p : ℕ → Bivariate) (n : ℕ → ℕ), (∀ i, i < n i) ∧
      (∀ b : Test u, Tendsto (fun i => packet u r (multiply u (empirical u (n i) (p i)) b))
        atTop (𝓝 (V (universal u r b)))) ∧
      Tendsto (fun i => budget u r (empirical u (n i) (p i))) atTop (𝓝 (‖V 1‖^2)) := by
  obtain ⟨p,hp⟩ := h.approximate
  let δ (i : ℕ) := 1/((i:ℝ)+1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose n hn hc he using fun i => choose_sample u r (p i) i (δ:=δ i) (by unfold δ; positivity)
  refine ⟨p,n,hn,fun b => ?_,?_⟩
  · let e (i : ℕ) := packet u r (multiply u (empirical u (n i) (p i)) b) -
      J (p i * universal u r b)
    have ht : Tendsto (fun i => ‖e i‖^2) atTop (𝓝 0) := by
      have hk := hd.mul_const ‖squarePacket u r b‖
      rw [zero_mul] at hk
      exact squeeze_zero (fun _ => sq_nonneg _) (fun i => he i b) hk
    have hz : Tendsto e atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt)
    have hr := hz.add (hp (universal u r b))
    simpa only [e,sub_add_cancel,zero_add] using hr
  · have hp' : Tendsto (fun i => ‖J (p i)‖^2) atTop (𝓝 (‖V 1‖^2)) := by
      simpa only [mul_one] using (hp 1).norm.pow 2
    have ht := squeeze_zero (fun _ => dist_nonneg) (fun i => (hc i).le) hd
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun i => dist_triangle _ (‖J (p i)‖^2) _) (by
          simpa only [zero_add] using ht.add (tendsto_iff_dist_tendsto_zero.mp hp')))

#print axioms choose_sample
#print axioms Diagonal.optimal_sequence
end ADM.Quantum.GravJoint.Local
