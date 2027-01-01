import GowdySpectrumRegular

/-!
# Identifying the regularized graph by its matrix elements

The computation uses the full quadratic action, including the infinite
scalar subtraction and the pair-creation tail. For any two coherent
words only finitely many nonconstant terms survive in a matrix element.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum.Regular
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048



def entry (F : Form) (w z : Label) := (F.mean:ℂ) * overlap w z +
  F.pair / 2 * conj (quad w) + conj F.pair / 2 * quad z

theorem term_entry (A : Prescription) (i : ℕ) (w z : Modes) :
    ⟪gen w,A.term z i⟫_ℂ =
       (2 * (((A.F i).mean - A.c i : ℝ):ℂ) + entry (A.F i) (w.val i) (z.val i))
         * ⟪gen w,gen z⟫_ℂ := by
  have e := inner_fill (pack w) (pack z) i ((pack w).val i) ((pack z).val i)
  rw [fill_self,fill_self] at e
  rw [gen,gen,Prescription.term,localAct,slot_apply,inner_fill_right,e]
  change _ * ⟪coherent (w.val i),siteEnergy (A.F i) (A.c i) (z.val i)⟫_ℂ =
    _ * (_ * ⟪coherent (w.val i),coherent (z.val i)⟫_ℂ)
  rw [siteEnergy_symbol,entry,Complex.ofReal_sub]
  ring

theorem act_entry (A : Prescription) (w z : Modes) {N : ℕ}
    (hw : ∀ i ≥ N, w.val i = origin) (hz : ∀ i ≥ N, z.val i = origin) :
    ⟪gen w,A.act z⟫_ℂ =
      ((mass A:ℂ) + ∑ i ∈ Finset.range N, entry (A.F i) (w.val i) (z.val i)) *
      ⟪gen w,gen z⟫_ℂ := by
  have hn : HasSum (fun i => entry (A.F i) (w.val i) (z.val i))
      (∑ i ∈ Finset.range N, entry (A.F i) (w.val i) (z.val i)) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    rw [Finset.mem_range,not_lt] at hi
    simp [entry,hw _ hi,hz _ hi,overlap_zero,quad_zero]
  have h := ((A.scalar.of_abs.hasSum.mapL Complex.ofRealCLM).mul_left (2:ℂ))
  have hm : HasSum (fun i => 2 * (((A.F i).mean - A.c i:ℝ):ℂ)) (mass A:ℂ) := by
    rw [mass,Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact h
  refine ((A.term_sum z).hasSum.mapL (innerSL ℂ (gen w))).unique ?_
  exact ((hm.add hn).mul_right ⟪gen w,gen z⟫_ℂ).congr_fun fun i => term_entry A i w z

theorem entry_twice (A : Prescription) (w z : Modes) (n i : ℕ) :
    entry (A.F i) (w.val i) ((twice n z).val i) =
       ((A.F i).mean:ℂ) * (keep n i:ℂ)^2 * overlap (w.val i) (z.val i)
       + conj (conj (A.F i).pair / 2 * quad (w.val i))
       + conj (A.F i).pair / 2 * quad (z.val i)
       - conj (A.F i).pair / 2 * (1-(keep n i:ℂ)^4) * quad (z.val i) := by
  simp only [entry,twice,damp,overlap_scale,quad_scale,map_mul,map_div₀,
    starRingEnd_self_apply,map_ofNat]
  ring

theorem L_matrix (A : Prescription) (n : ℕ) (w z : Modes) :
    ⟪gen w,L A n (gen z)⟫_ℂ = ⟪gen w,atten n z • A.act (twice n z)⟫_ℂ := by
  obtain ⟨N,hN⟩ := w.property
  obtain ⟨M,hM⟩ := z.property
  let K := max n (max N M)
  have hn : n ≤ K := le_max_left _ _
  have hw (i) (hi : K ≤ i) := hN i (by unfold K at hi; omega)
  have hz (i) (hi : K ≤ i) := hM i (by unfold K at hi; omega)
  have ht (i) (hi : K ≤ i) : (twice n z).val i = origin :=
    damp_zero _ _ (damp_zero _ _ (hz i hi))
  have hb : atten n z * ⟪gen w,gen (twice n z)⟫_ℂ =
      ⟪D n (gen w),D n (gen z)⟫_ℂ := by
    rw [← B_inner,B_gen,inner_smul_right]
  rw [inner_smul_right,act_entry A w _ hw ht,mul_left_comm (atten n z),hb]
  simp only [L,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,inner_add_right,inner_sub_right,inner_smul_right,
    cross_right,B_inner,number_matrix A n w z hn,create_apply A n w hw,create_apply A n z hz,
    mix_apply A n z hz,inner_smul_left,entry_twice,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    map_sum]
  ring

theorem L_gen (A : Prescription) (n : ℕ) (w : Modes) :
    L A n (gen w) = atten n w • A.act (twice n w) :=
  test_inner (fun z => L_matrix A n z w)

theorem regular_graph (A : Prescription) (n : ℕ) (x : Sector) :
    (B n x,L A n x) ∈ A.full.graph := by
  rw [A.full_graph]
  refine gen_induction (P := fun y => (B n y,L A n y) ∈ A.graph) x
    (A.graph_closed.preimage ((B n).continuous.prodMk (L A n).continuous)) ?_ ?_
    (fun a b ha hb => ?_) (fun c a ha => ?_)
  · intro w
    simp only [L_gen,B_gen]
    exact A.graph.smul_mem _ (A.graph_gen _)
  · simp only [map_zero]
    exact A.graph.zero_mem
  · simp only [map_add]
    exact A.graph.add_mem ha hb
  · simp only [map_smul]
    exact A.graph.smul_mem c ha

theorem full_selfAdjoint (A : Prescription) : IsSelfAdjoint A.full :=
  Criterion.selfAdjoint A.full_closed A.full_dense (fun x y => (A.full_symmetric x y).symm)
    B (L A) B_bound B_limit (regular_graph A)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (margin_nonneg A)) (skew_bound A)

#print axioms act_entry
#print axioms L_gen
#print axioms regular_graph
#print axioms full_selfAdjoint
end ADM.Gowdy.Operator.Spectrum.Regular
