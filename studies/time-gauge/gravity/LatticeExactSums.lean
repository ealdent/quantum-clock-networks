import LatticeExactMatrix

/-! # Closure of the symmetry and charge conditions under summation -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 480000
open LatticeLift

theorem sum_mean {ι : Type} {a : ι → R} {b : R} {m : ι → ℝ}
    (hv : ∀ x, HasSum (fun i => eval x (a i)) (eval x b))
    (hm : Summable m) (he : ∀ i x, |eval x (a i)| ≤ m i) (g : R) :
    HasSum (fun i => avg (g * a i)) (avg (g*b)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have e := ((tendsto_const_nhds (x := ∑' i, m i)).sub hm.hasSum).mul_const (avg (1+g^2))
  rw [sub_self,zero_mul] at e
  refine squeeze_zero (fun S => norm_nonneg _) (fun S => ?_) e
  have h (x : Point) : |eval x ((∑ i ∈ S, a i) - b)| ≤ (∑' i, m i) - ∑ i ∈ S, m i := by
    have p := (hv x).add hm.hasSum
    have n := hm.hasSum.sub (hv x)
    have hp := p.summable.sum_le_tsum S (fun i _ =>
      neg_le_iff_add_nonneg.mp (abs_le.mp (he i x)).1)
    have hn := n.summable.sum_le_tsum S (fun i _ =>
      sub_nonneg.mpr (abs_le.mp (he i x)).2)
    rw [p.tsum_eq,Finset.sum_add_distrib] at hp
    rw [n.tsum_eq,Finset.sum_sub_distrib] at hn
    rw [map_sub,map_sum]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₀ := test_bound g _ h
  rw [mul_sub,Finset.mul_sum,map_sub,map_sum] at h₀
  exact h₀

theorem sum_three {ι : Type} {a : ι → I → ℝ} {b : I → ℝ}
    (h : ∀ j, HasSum (fun i => a i j) (b j)) :
    HasSum (fun i => ∑ j, a i j) (∑ j, b j) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

def Gauge (h : Tensor R) (X : Mat) : Prop :=
  ∀ s, Sym (X s) ∧ ∀ j, avg (flux h (X s) j) = 0

variable {h : Tensor R} {X Y : Mat}

theorem Gauge.zero : Gauge h 0 := by
  intro s
  refine ⟨fun _ _ => rfl,fun j => ?_⟩
  rw [Pi.zero_apply,flux_mean,zero_pair,map_zero]

theorem Gauge.add (hx : Gauge h X) (hy : Gauge h Y) : Gauge h (X+Y) := by
  intro s
  refine ⟨sym_plus (hx s).1 (hy s).1,fun j => ?_⟩
  rw [Pi.add_apply,flux_right,map_add,(hx s).2,(hy s).2,add_zero]

theorem Gauge.neg (hx : Gauge h X) : Gauge h (-X) := by
  intro s
  refine ⟨fun i j => congrArg Neg.neg ((hx s).1 i j),fun j => ?_⟩
  rw [Pi.neg_apply,← neg_one_smul ℝ (X s),flux_scale_right,map_smul,(hx s).2,smul_zero]

theorem Gauge.partial {U : ℕ → Mat} (hu : ∀ n, Gauge h (U n)) (n : ℕ) :
    Gauge h (∑ i ∈ Finset.range n, U i) := by
  induction n with
  | zero => rw [Finset.range_zero,Finset.sum_empty]; exact Gauge.zero
  | succ n ih => rw [Finset.sum_range_succ]; exact ih.add (hu n)

theorem Gauge.sum {ι : Type} {U : ι → Mat} {m : ι → ℝ}
    (hu : ∀ n, Gauge h (U n)) (hm : Summable m)
    (he : ∀ n s i j x, |eval x (U n s i j)| ≤ m n)
    (hs : ∀ s i j x, HasSum (fun n => eval x (U n s i j)) (eval x (X s i j))) :
    Gauge h X := by
  intro s
  constructor
  · intro i j
    apply eval_ext
    intro x
    have e := hs s i j x
    simp_rw [show ∀ n, U n s i j = U n s j i from fun n => (hu n s).1 i j] at e
    exact e.unique (hs s j i x)
  · intro j
    have e : HasSum (fun n => avg (flux h (U n s) j)) (avg (flux h (X s) j)) := by
      simp only [flux_mean,pair_comm _ (dT chart j h)]
      simp only [pair,map_sum]
      exact sum_three fun i => sum_three fun l =>
        sum_mean (hs s i l) hm (fun n x => he n s i l x) (dT chart j h i l)
    simp_rw [fun n => (hu n s).2 j] at e
    exact e.unique hasSum_zero

structure Safe (h : Tensor R) (X : Mat) (r : ℝ) : Prop where
  cost : Mcost X r
  gauge : Gauge h X

variable {r u : ℝ}

theorem Safe.zero : Safe h 0 0 := ⟨Mcost.zero,Gauge.zero⟩

theorem Safe.add (hx : Safe h X r) (hy : Safe h Y u) : Safe h (X+Y) (r+u) :=
  ⟨hx.cost.add hy.cost,hx.gauge.add hy.gauge⟩

theorem Safe.mono (hx : Safe h X r) (e : r ≤ u) : Safe h X u := ⟨hx.cost.mono e,hx.gauge⟩

theorem Safe.complete {M : ℝ} (_hm : 0 < M) (U : ℕ → Mat)
    (hu : ∀ n, Safe h (U n) (M*(1/2:ℝ)^n)) :
    ∃ Z, Safe h Z (2*M) ∧ ∀ n, Safe h (Z - ∑ i ∈ Finset.range n, U i) (2*M*(1/2:ℝ)^n) := by
  have hb : HasSum (fun n : ℕ => M*(1/2:ℝ)^n) (2*M) := by
    convert (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left M
      using 1
    ring
  choose z hz hs using fun i j =>
    cost_sum (X := fun n s => U n s i j) (fun n => (hu n).cost i j) hb
  let Z : Mat := fun s i j => z i j s
  have hg : Gauge h Z := Gauge.sum (U := U) (fun n => (hu n).gauge) hb.summable
    (fun n s i j x => ((hu n).cost i j).eval s x) (fun s i j x => hs i j s x)
  refine ⟨Z,⟨hz,hg⟩,fun n => ⟨?_,?_⟩⟩
  · intro i j
    have ht : HasSum (fun k : ℕ => M*(1/2:ℝ)^(k+n)) (2*M*(1/2:ℝ)^n) := by
      simpa only [pow_add,mul_assoc] using hb.mul_right ((1/2:ℝ)^n)
    obtain ⟨Y,hY,hk⟩ := cost_sum (X := fun k s => U (k+n) s i j)
      (fun k => (hu (k+n)).cost i j) ht
    have e : (fun s => (Z - ∑ k ∈ Finset.range n, U k) s i j) = Y := by
      funext s
      apply eval_ext
      intro x
      simp only [Pi.sub_apply,Finset.sum_apply,map_sub,map_sum]
      exact ((hasSum_nat_add_iff' n).mpr (hs i j s x)).unique (hk s x)
    rw [e]
    exact hY
  · rw [sub_eq_add_neg]
    exact hg.add (Gauge.partial (fun k => (hu k).gauge) n).neg

#print axioms Gauge.sum
#print axioms Safe.complete
end ADM.Quantum.LatticeExact
