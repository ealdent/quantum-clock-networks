import LatticeExactBlock

/-! # Summing the harmonic trace and divergence lifts -/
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
open LatticeCharge (Site Data)

theorem weak_center {ι : Type} {a : ι → Term} {f : Family} (hf : Series f a)
    (hs : Summable (fun i => (a i).light)) (s : ℝ) (x : Point) :
    HasSum (fun n => eval x (center ((a n).value s))) (eval x (center (f s))) := by
  have hm := sum_mean (a := fun i => (a i).value s) (b := f s) (hf s) hs
    (fun n y => (a n).eval_light s y) 1
  simpa only [center,one_mul,map_sub,map_smul,smul_eq_mul,map_one,mul_one] using (hf s x).sub hm

theorem sum_block {ι : Type} {A : ι → Block} {w : ι → ℝ} {r : ℝ}
    (S : Finset Site) (x : Data) (hs : Summable w) (hr : (∑' n, w n) ≤ r)
    (hb : ∀ n i j, (A n i j).mass ≤ 100*w n) (hc : ∀ n s, Correction (render (A n) s)) :
    ∃ Z : Mat, Safe (metricField S x) Z (100*r) ∧
      (∀ s y, HasSum (fun n => eval y (pair delta (render (A n) s))) (eval y (pair delta (Z s)))) ∧
      (∀ s y i, HasSum (fun n => eval y (divT chart (render (A n) s) i)) (eval y (divT chart (Z s) i))) := by
  have hu := hs.mul_left 100
  have hm (i j : I) : Summable (fun n => (A n i j).mass) :=
    Summable.of_nonneg_of_le (fun n => (A n i j).nonneg) (fun n => hb n i j) hu
  choose z hz using fun i j => realize (fun n => A n i j) (hm i j)
  let Z : Mat := fun s i j => z i j s
  have hp : Mcost Z (100*r) := by
    intro i j
    refine ⟨ι,fun n => A n i j,hz i j,hm i j,
      ((hm i j).tsum_le_tsum (fun n => hb n i j) hu).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)
  have hg : Gauge (metricField S x) Z := by
    apply Gauge.sum (U := fun n => render (A n)) _ hu
    · exact fun n s i j y => ((A n i j).eval_le s y).trans (hb n i j)
    · exact fun s i j y => hz i j s y
    · exact fun n s => ⟨(hc n s).sym,(hc n s).no_mean S x⟩
  refine ⟨Z,⟨hp,hg⟩,fun s y => ?_,fun s y i => ?_⟩
  · simp only [pair_delta,diag,map_sum]
    exact sum_three fun i => hz i i s y
  · simp only [divT,map_sum]
    exact sum_three fun k => (hz k i).d (hm k i) s y k

theorem solve_trace (S : Finset Site) (x : Data) {f : Family} {r : ℝ} (hf : Cost f r) :
    ∃ Z : Mat, Safe (metricField S x) Z (100*r) ∧
      ∀ s, pair delta (Z s) = f s ∧ divT chart (Z s) = 0 := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  choose A hb hc using fun n => trace_block (a n)
  obtain ⟨Z,hz,ht,hd⟩ := sum_block (A := A) S x hs he hb (fun n s => (hc n s).1)
  refine ⟨Z,hz,fun s => ⟨?_,?_⟩⟩
  · apply eval_ext
    intro y
    have e := ht s y
    simp_rw [show ∀ n, pair delta (render (A n) s) = (a n).value s from fun n => (hc n s).2.1] at e
    exact e.unique (hf s y)
  · funext j
    apply eval_ext
    intro y
    have e := hd s y j
    simp_rw [show ∀ n, divT chart (render (A n) s) = 0 from fun n => (hc n s).2.2] at e
    simp only [Pi.zero_apply,map_zero] at e ⊢
    exact e.unique hasSum_zero

theorem solve_spike (S : Finset Site) (x : Data) {f : Family} {r : ℝ} (hf : Weak f r)
    (hm : ∀ s, avg (f s) = 0) (l : I) :
    ∃ Z : Mat, Safe (metricField S x) Z (100*r) ∧
      ∀ s, pair delta (Z s) = 0 ∧ divT chart (Z s) = spike l (f s) := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  choose A hb hc using fun n => divergence_block (a n) l
  obtain ⟨Z,hz,ht,hd⟩ := sum_block (A := A) S x hs he hb (fun n s => (hc n s).1)
  refine ⟨Z,hz,fun s => ⟨?_,?_⟩⟩
  · apply eval_ext
    intro y
    have e := ht s y
    simp_rw [show ∀ n, pair delta (render (A n) s) = 0 from fun n => (hc n s).2.1] at e
    simp only [map_zero] at e ⊢
    exact e.unique hasSum_zero
  · funext j
    apply eval_ext
    intro y
    have e := hd s y j
    simp_rw [show ∀ n, divT chart (render (A n) s) = spike l (center ((a n).value s))
      from fun n => (hc n s).2.2] at e
    by_cases hj : j=l
    · have h' := weak_center hf hs s y
      rw [show center (f s) = f s by rw [center,hm,zero_smul,sub_zero]] at h'
      simp only [spike,hj,if_true] at e ⊢
      exact e.unique h'
    · simp only [spike,if_neg hj,map_zero] at e ⊢
      exact e.unique hasSum_zero

#print axioms solve_trace
#print axioms solve_spike
end ADM.Quantum.LatticeExact
