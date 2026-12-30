import TorusLapseSum
import TorusLapseWave

/-! # Uniform metric gauge inverse on the full trace and centered divergence range -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeExact (center)
variable {f : Family E} {y : RHS E} {r : ℝ}

theorem scalar_inverse (hf : Cost f r) : ∃ v : Data E, Budget v r ∧ projection v = (f,0) := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  choose u hu hp using fun n => scalar_wave (a n)
  obtain ⟨v,hv,hv'⟩ := sum_budget hu hs.hasSum
  obtain ⟨ht,hd⟩ := hv'.project hu hs
  refine ⟨v,hv.mono he,Prod.ext ?_ ?_⟩
  · funext s
    apply eval_ext
    intro x
    have ht' := ht s x
    simp only [hp] at ht'
    exact ht'.unique (hf s x)
  · funext j s
    apply eval_ext
    intro x
    have hd' := hd s x j
    simp only [hp,Pi.zero_apply,map_zero] at hd' ⊢
    exact hd'.unique hasSum_zero

theorem vector_inverse (hf : Weak f r) (hm : ∀ s, avg (f s) = 0) (l : I) :
    ∃ v : Data E, Budget v (5*r) ∧ projection v = (0,entry l f) := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  choose u hu hp using fun n => vector_wave (a n) l
  obtain ⟨v,hv,hv'⟩ := sum_budget hu (hs.hasSum.mul_left 5)
  obtain ⟨ht,hd⟩ := hv'.project hu (hs.mul_left 5)
  refine ⟨v,hv.mono (mul_le_mul_of_nonneg_left he (by norm_num)),Prod.ext ?_ ?_⟩
  · funext s
    apply eval_ext
    intro x
    have ht' := ht s x
    simp only [hp,Pi.zero_apply,map_zero] at ht' ⊢
    exact ht'.unique hasSum_zero
  · funext j s
    apply eval_ext
    intro x
    have hd' := hd s x j
    by_cases hj : j=l
    · have e := weak_center hf hs s x
      rw [show center (f s) = f s by rw [center,hm,zero_smul,sub_zero]] at e
      simp only [hp,entry,hj,if_true] at hd' ⊢
      exact hd'.unique e
    · simp only [hp,entry,if_neg hj,Pi.zero_apply,map_zero] at hd' ⊢
      exact hd'.unique hasSum_zero

theorem inverse (hy : Source y r) : ∃ v : Data E, Budget v (16*r) ∧ projection v = y := by
  obtain ⟨t,ht,et⟩ := scalar_inverse hy.scalar
  choose v hv ev using fun i => vector_inverse (hy.vector i) (hy.centered i) i
  refine ⟨t + v 0 + v 1 + v 2,?_,?_⟩
  · exact (((ht.add (hv 0)).add (hv 1)).add (hv 2)).mono (le_of_eq (by ring))
  · rw [map_add,map_add,map_add,et,ev,ev,ev]
    apply Prod.ext
    · simp
    · funext j
      fin_cases j <;> simp [entry]

theorem iterate (F : Data E → RHS E) {M : ℝ} (hm : 0 < M)
    (base : Source (F 0) (M/16))
    (lip : ∀ (u v : Data E) {a : ℝ}, Budget v a →
      Source (F (u+v) - F u - projection v) (a/32)) :
    ∃ u : Data E, Budget u (2*M) ∧ F u = 0 := by
  refine LatticeExact.solve Budget Source projection F 16 M 9 (by norm_num) hm
    (by norm_num) Budget.zero (fun ha hb => ha.add hb) (fun ha hb => ha.mono hb)
    Budget.complete (fun ha hb => ha.add hb) (fun ha hb => ha.mono hb)
    (fun h => Source.sep h) (fun ha => ha.source) (fun _ hb => inverse hb.neg) base ?_
  intro u v a _ _ _ hv
  norm_num
  exact lip u v hv

#print axioms inverse
#print axioms iterate
end ADM.Quantum.TorusLapse
