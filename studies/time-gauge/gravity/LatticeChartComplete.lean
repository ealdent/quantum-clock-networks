import LatticeChartLinear

/-! # Absolute summation of curves with geometric budgets -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cost_sum {ι : Type} {X : ι → (Family E)} {m : ι → ℝ} {b : ℝ}
    (hx : ∀ i, Cost (X i) (m i)) (hm : HasSum m b) :
    ∃ z, Cost z b ∧ ∀ s x, HasSum (fun i => eval x (X i s)) (eval x (z s)) := by
  unfold Cost Fits at hx
  choose κ a hs ha he using hx
  let d := fun i : Σ i, κ i => a i.1 i.2
  have hw : Summable fun i => ∑' j, (a i j).mass := Summable.of_nonneg_of_le
    (fun i => tsum_nonneg fun j => (a i j).nonneg) he hm.summable
  have hd : Summable (fun i => (d i).mass) :=
    (summable_sigma_of_nonneg (fun i => (d i).nonneg)).mpr ⟨ha,hw⟩
  obtain ⟨z,hz⟩ := realize d hd
  refine ⟨z,⟨_,d,hz,hd,?_⟩,fun s x => (hz s x).sigma (fun i => hs i s x)⟩
  rw [hd.tsum_sigma]
  exact (hw.tsum_le_tsum he hm.summable).trans hm.tsum_eq.le

theorem Cost.complete {M : ℝ} (_hm : 0 < M) (X : ℕ → (Family E))
    (hx : ∀ n, Cost (X n) (M*(1/2:ℝ)^n)) :
    ∃ z, Cost z (2*M) ∧ ∀ n, Cost (z - ∑ i ∈ Finset.range n, X i) (2*M*(1/2:ℝ)^n) := by
  have hi : HasSum (fun n : ℕ => M*(1/2:ℝ)^n) (2*M) := by
    have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left M
    convert h using 1
    ring
  obtain ⟨z,hz,hs⟩ := cost_sum hx hi
  refine ⟨z,hz,fun n => ?_⟩
  have ht : HasSum (fun i : ℕ => M*(1/2:ℝ)^(i+n)) (2*M*(1/2:ℝ)^n) := by
    simpa only [pow_add,mul_assoc] using hi.mul_right ((1/2:ℝ)^n)
  obtain ⟨y,hy,hk⟩ := cost_sum (X := fun i => X (i+n)) (fun i => hx (i+n)) ht
  have e : z - ∑ i ∈ Finset.range n, X i = y := by
    funext s
    apply eval_ext
    intro x
    rw [Pi.sub_apply,map_sub,Finset.sum_apply,map_sum]
    exact ((hasSum_nat_add_iff' n).mpr (hs s x)).unique (hk s x)
  rw [e]
  exact hy

#print axioms Cost.complete
end ADM.Quantum.LatticeChart
