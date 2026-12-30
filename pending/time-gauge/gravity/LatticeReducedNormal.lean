import LatticeExactVacuum

/-! # The closed complement of every inhomogeneous TT wave
The correction is TT-orthogonal on the whole torus lattice at every
amplitude angle, even to modes outside the input set. -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)

structure Normal (A : Tensor R) : Prop where
  sym : Sym A
  orth : ∀ ⦃p : Lattice⦄ ⦃B : Tensor ℝ⦄, p ≠ 0 → TT p B → ∀ r,
    avg (pair (tensor p B r) A) = 0

structure Regular (X : Mat) (r : ℝ) : Prop where
  cost : Mcost X r
  normal : ∀ s, Normal (X s)

variable {A B : Tensor R} {X Y : Mat} {r u : ℝ}

theorem of_correction (h : Correction A) : Normal A := by
  refine ⟨h.sym, fun p D hp hd f => ?_⟩
  rw [← field_pair, packT_tensor]
  exact h.orth hp hd f

theorem Normal.section (h : Normal A) (i : TensorForm.Index) :
    pairing (packT A) (TensorForm.vector i) = 0 := by
  rw [HJ.Sample.pair_symm]
  have hi := TensorForm.forward_ne i.1.property
  have e := h.orth hi (LatticeTT.pol_tt hi i.2.1) (TensorForm.shift i.2.2)
  rw [← field_pair,packT_tensor] at e
  exact e

theorem Normal.metric (h : Normal A) (S : Finset Site) (x : Data) :
    avg (pair A (metricField S x)) = 0 := by
  rw [← field_pair,metric_pack]
  simp only [synth,LatticeCharge.sectionField,map_sum,map_add,map_smul,h.section,
    smul_zero,zero_add,Finset.sum_const_zero]

theorem Regular.safe (h : Regular X r) (S : Finset Site) (x : Data) :
    Safe (metricField S x) X r := by
  refine ⟨h.cost,fun s => ⟨(h.normal s).sym,fun i => ?_⟩⟩
  rw [flux_coeff]
  simp only [synth,LatticeCharge.sectionField,map_sum,map_add,map_smul,
    LatticeCharge.partial_sine,LatticeCharge.partial_cosine,(h.normal s).section,smul_zero,
    zero_add,Finset.sum_const_zero]

theorem Normal.add (h : Normal A) (k : Normal B) : Normal (A+B) :=
  ⟨sym_plus h.sym k.sym,fun _ _ hp hd f => by
    rw [pair_add,map_add,h.orth hp hd,k.orth hp hd,add_zero]⟩

theorem Normal.neg (h : Normal A) : Normal (-A) :=
  ⟨fun i j => congrArg Neg.neg (h.sym i j),fun _ _ hp hd f => by
    rw [← neg_one_smul ℝ A,pair_rate,map_smul,h.orth hp hd,smul_zero]⟩

theorem Regular.zero : Regular 0 0 := ⟨Mcost.zero,fun _ => of_correction Correction.zero⟩

theorem Regular.add (hx : Regular X r) (hy : Regular Y u) : Regular (X+Y) (r+u) :=
  ⟨hx.cost.add hy.cost,fun s => (hx.normal s).add (hy.normal s)⟩

theorem Regular.mono (hx : Regular X r) (e : r ≤ u) : Regular X u :=
  ⟨hx.cost.mono e,hx.normal⟩

theorem Normal.sum {ι : Type} {U : ι → Mat} {m : ι → ℝ}
    (hu : ∀ n s, Normal (U n s)) (hm : Summable m)
    (he : ∀ n s i j x, |eval x (U n s i j)| ≤ m n)
    (hs : ∀ s i j x, HasSum (fun n => eval x (U n s i j)) (eval x (X s i j))) (s : ℝ) :
    Normal (X s) := by
  constructor
  · intro i j
    apply eval_ext
    intro x
    have e := hs s i j x
    simp_rw [show ∀ n, U n s i j = U n s j i from fun n => (hu n s).sym i j] at e
    exact e.unique (hs s j i x)
  · intro p D hp hd f
    have e : HasSum (fun n => avg (pair (tensor p D f) (U n s)))
        (avg (pair (tensor p D f) (X s))) := by
      simp only [pair,map_sum]
      exact sum_three fun i => sum_three fun l =>
        sum_mean (hs s i l) hm (fun n x => he n s i l x) (tensor p D f i l)
    simp_rw [fun n => (hu n s).orth hp hd f] at e
    exact e.unique hasSum_zero

theorem Regular.complete {M : ℝ} (hm : 0 < M) (U : ℕ → Mat)
    (hu : ∀ n, Regular (U n) (M*(1/2:ℝ)^n)) :
    ∃ Z, Regular Z (2*M) ∧ ∀ n, Regular (Z - ∑ i ∈ Finset.range n, U i) (2*M*(1/2:ℝ)^n) := by
  obtain ⟨Z,hz,ht⟩ := Safe.complete hm U (fun n => (hu n).safe ∅ 0)
  have hb : HasSum (fun n : ℕ => M*(1/2:ℝ)^n) (2*M) := by
    convert (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left M
      using 1
    ring
  have hs (s : ℝ) (i j : I) (x : Point) :
      HasSum (fun n => eval x (U n s i j)) (eval x (Z s i j)) := by
    have hsm : Summable (fun n => eval x (U n s i j)) :=
      Summable.of_norm_bounded hb.summable (fun n => ((hu n).cost i j).eval s x)
    suffices e : Tendsto (fun n => ∑ l ∈ Finset.range n, eval x (U l s i j)) atTop
        (𝓝 (eval x (Z s i j))) by
      rw [← tendsto_nhds_unique hsm.hasSum.tendsto_sum_nat e]
      exact hsm.hasSum
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have b : Tendsto (fun n : ℕ => 2*M*(1/2:ℝ)^n) atTop (𝓝 0) :=
      by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (2*M)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) b
    simpa only [Pi.sub_apply,Finset.sum_apply,map_sub,map_sum,Real.norm_eq_abs,
      abs_sub_comm] using ((ht n).cost i j).eval s x
  have hn : ∀ s, Normal (Z s) := Normal.sum (U := U) (fun n => (hu n).normal)
    hb.summable (fun n s i j x => ((hu n).cost i j).eval s x) hs
  refine ⟨Z,⟨hz.cost,hn⟩,fun n => ⟨(ht n).cost,fun s => ?_⟩⟩
  rw [sub_eq_add_neg,Pi.add_apply,Pi.neg_apply]
  apply (hn s).add
  apply Normal.neg
  induction n with
  | zero => rw [Finset.range_zero,Finset.sum_empty]; exact Regular.zero.normal s
  | succ n ih => rw [Finset.sum_range_succ,Pi.add_apply]; exact ih.add ((hu n).normal s)

#print axioms Regular.complete
#print axioms Normal.metric
end ADM.Quantum.LatticeReduced
