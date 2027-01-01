import LatticeReducedNormal

/-! # A simultaneous trace/divergence inverse in the TT complement -/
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

theorem regular_sum {ι : Type} {A : ι → Block} {w : ι → ℝ} {r : ℝ} {y : RHS}
    (hs : Summable w) (hr : (∑' n, w n) ≤ r)
    (hb : ∀ n i j, (A n i j).mass ≤ 100*w n) (hc : ∀ n s, Correction (render (A n) s))
    (ht : ∀ s x, HasSum (fun n => eval x (pair delta (render (A n) s))) (eval x (y.1 s)))
    (hd : ∀ s x i, HasSum (fun n => eval x (divT chart (render (A n) s) i)) (eval x (y.2 i s))) :
    ∃ Z, Regular Z (100*r) ∧ linear Z = y := by
  have hu := hs.mul_left 100
  have hm (i j : I) : Summable (fun n => (A n i j).mass) :=
    Summable.of_nonneg_of_le (fun n => (A n i j).nonneg) (fun n => hb n i j) hu
  choose z hz using fun i j => realize (fun n => A n i j) (hm i j)
  let Z : Mat := fun s i j => z i j s
  have hn : ∀ s, Normal (Z s) := Normal.sum (U := fun n => render (A n))
    (fun n s => of_correction (hc n s)) hu
    (fun n s i j x => ((A n i j).eval_le s x).trans (hb n i j))
    (fun s i j x => hz i j s x)
  refine ⟨Z,⟨?_,hn⟩,Prod.ext ?_ ?_⟩
  · intro i j
    refine ⟨ι,fun n => A n i j,hz i j,hm i j,
      ((hm i j).tsum_le_tsum (fun n => hb n i j) hu).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)
  · funext s
    apply eval_ext
    intro x
    refine HasSum.unique ?_ (ht s x)
    change HasSum _ (eval x (pair delta (Z s)))
    simp only [pair_delta,diag,map_sum]
    exact sum_three fun i => hz i i s x
  · funext j s
    apply eval_ext
    intro x
    refine HasSum.unique ?_ (hd s x j)
    change HasSum _ (eval x (divT chart (Z s) j))
    simp only [divT,map_sum]
    exact sum_three fun k => (hz k j).d (hm k j) s x k

theorem trace_lift {f : Family} {r : ℝ} (hf : Cost f r) :
    ∃ Z, Regular Z (100*r) ∧ linear Z = (f,0) := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  choose A hb hc using fun n => trace_block (a n)
  refine regular_sum hs he hb (fun n s => (hc n s).1) ?_ ?_
  · intro s x
    simp_rw [fun n => (hc n s).2.1]
    exact hf s x
  · intro s x j
    simp only [fun n => (hc n s).2.2,Pi.zero_apply,map_zero]
    exact hasSum_zero

def entry (i : I) (f : Family) : I → Family := fun j => if j = i then f else 0

theorem vector_lift {f : Family} {r : ℝ} (hf : Weak f r) (hm : ∀ s, avg (f s) = 0) (l : I) :
    ∃ Z, Regular Z (100*r) ∧ linear Z = (0,entry l f) := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  choose A hb hc using fun n => divergence_block (a n) l
  refine regular_sum hs he hb (fun n s => (hc n s).1) ?_ ?_
  · intro s x
    simp only [fun n => (hc n s).2.1,Pi.zero_apply,map_zero]
    exact hasSum_zero
  · intro s x j
    simp_rw [fun n => (hc n s).2.2]
    by_cases hj : j=l
    · have e := weak_center hf hs s x
      rw [show center (f s) = f s by rw [center,hm,zero_smul,sub_zero]] at e
      simpa only [entry,spike,hj,if_true] using e
    · simp only [entry,spike,if_neg hj,Pi.zero_apply,map_zero]
      exact hasSum_zero

theorem inverse {y : RHS} {r : ℝ} (hy : Source y r) :
    ∃ Z, Regular Z (400*r) ∧ linear Z = y := by
  obtain ⟨T,ht,et⟩ := trace_lift hy.scalar
  choose V hv ev using fun i => vector_lift (hy.vector i) (hy.centered i) i
  refine ⟨T + V 0 + V 1 + V 2,?_,?_⟩
  · exact (((ht.add (hv 0)).add (hv 1)).add (hv 2)).mono (le_of_eq (by ring))
  · rw [map_add,map_add,map_add,et,ev,ev,ev]
    apply Prod.ext
    · simp
    · funext j
      fin_cases j <;> simp [entry]

#print axioms inverse
end ADM.Quantum.LatticeReduced
