import LatticeChartBlock

/-! # Trace-divergence inversion with equivariance under translations -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)


theorem weak_center {ι : Type} {a : ι → (Term E)} {f : (Family E)} (hf : Series f a)
    (hs : Summable (fun i => (a i).light)) (s : E) (x : Point) :
    HasSum (fun n => eval x (center ((a n).value s))) (eval x (center (f s))) := by
  have hm := sum_mean (a := fun i => (a i).value s) (b := f s) (hf s) hs
    (fun n y => (a n).eval_light s y) 1
  simpa only [center,one_mul,map_sub,map_smul,smul_eq_mul,map_one,mul_one] using (hf s x).sub hm


abbrev free (E : Type) : Relation E := fun _ _ _ => False

theorem regular_sum {ι : Type} {A : ι → (Block E)} {w : ι → ℝ} {r : ℝ} {y : (RHS E)}
    (hs : Summable w) (hr : (∑' n, w n) ≤ r)
    (hb : ∀ n i j, (A n i j).mass ≤ 100*w n) (hc : ∀ n s, Complement (render (A n) s))
    (ht : ∀ s x, HasSum (fun n => eval x (pair delta (render (A n) s))) (eval x (y.1 s)))
    (hd : ∀ s x i, HasSum (fun n => eval x (divT chart (render (A n) s) i)) (eval x (y.2 i s))) :
    ∃ Z, Regular (free E) Z (100*r) ∧ linear Z = y := by
  have hu := hs.mul_left 100
  have hm (i j : I) : Summable (fun n => (A n i j).mass) :=
    Summable.of_nonneg_of_le (fun n => (A n i j).nonneg) (fun n => hb n i j) hu
  choose z hz using fun i j => realize (fun n => A n i j) (hm i j)
  let Z : (Mat E) := fun s i j => z i j s
  have hn : ∀ s, Complement (Z s) := Complement.sum (U := fun n => render (A n))
    (fun n s => hc n s) hu
    (fun n s i j x => ((A n i j).eval_le s x).trans (hb n i j))
    (fun s i j x => hz i j s x)
  refine ⟨Z,⟨?_,hn,fun _ _ _ h => h.elim⟩,Prod.ext ?_ ?_⟩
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

theorem trace_lift (G : Geometry) {f : (Family E)} {r : ℝ} (hf : Cost f r) :
    ∃ Z, Regular (free E) Z (100*r) ∧ linear Z = (f,0) := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  choose A hb hc using fun n => trace_block G (a n)
  refine regular_sum hs he hb (fun n s => (hc n s).1) ?_ ?_
  · intro s x
    simp_rw [fun n => (hc n s).2.1]
    exact hf s x
  · intro s x j
    simp only [fun n => (hc n s).2.2,Pi.zero_apply,map_zero]
    exact hasSum_zero

def entry (i : I) (f : (Family E)) : I → (Family E) := fun j => if j = i then f else 0

theorem vector_lift (G : Geometry) {f : (Family E)} {r : ℝ} (hf : Weak f r) (hm : ∀ s, avg (f s) = 0) (l : I) :
    ∃ Z, Regular (free E) Z (100*r) ∧ linear Z = (0,entry l f) := by
  obtain ⟨ι,a,hf,hs,he⟩ := hf
  choose A hb hc using fun n => divergence_block G (a n) l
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

theorem free_inverse (G : Geometry) {y : (RHS E)} {r : ℝ} (hy : Source y r) :
    ∃ Z, Regular (free E) Z (400*r) ∧ linear Z = y := by
  obtain ⟨T,ht,et⟩ := trace_lift G hy.scalar
  choose V hv ev using fun i => vector_lift G (hy.vector i) (hy.centered i) i
  refine ⟨T + V 0 + V 1 + V 2,?_,?_⟩
  · exact (((ht.add (hv 0)).add (hv 1)).add (hv 2)).mono (le_of_eq (by ring))
  · rw [map_add,map_add,map_add,et,ev,ev,ev]
    apply Prod.ext
    · simp
    · funext j
      fin_cases j <;> simp [entry]


theorem inverse (G : Geometry) {η : Relation E} {y : RHS E} {r : ℝ} (hy : Fixed η y r) :
    ∃ Z, Regular η Z (400*r) ∧ linear Z = y := by
  obtain ⟨Z,hz,he⟩ := free_inverse G hy.bound
  subst y
  refine ⟨Z,⟨hz.cost,hz.aligned.comp,?_⟩,rfl⟩
  intro s t u h
  exact G.unique (hz.aligned.comp s).cut (hz.aligned.comp t).cut
    (hz.aligned.comp s).sym (hz.aligned.comp t).sym (hy.moves.scalar h) (hy.moves.vector h)

theorem nonlinear (G : Geometry) {η : Relation E} (F : Mat E → RHS E) (M : ℝ)
    (hm : 0 < M) (base : Fixed η (F 0) (M/400))
    (lip : ∀ {X Y : Mat E} {a : ℝ}, Regular η X (2*M) → 0 ≤ a → a ≤ 2*M →
      Regular η Y a → Fixed η (F (X+Y) - F X - linear Y) (a/800)) :
    ∃ Z, Regular η Z (2*M) ∧ F Z = 0 := by
  refine LatticeExact.solve (Regular η) (Fixed η) linear F 400 M 3 (by norm_num) hm
    (by norm_num) Regular.zero (fun ha hb => ha.add hb) (fun ha hb => ha.mono hb)
    (Regular.complete hm) (fun ha hb => ha.add hb) (fun ha hb => ha.mono hb)
    (fun h => Source.sep fun ε hε => (h ε hε).bound)
    (fun ha => ha.linear) (fun _ hb => inverse G hb.neg) base ?_
  intro X Y a hx h₀ h₁ hy
  norm_num
  exact lip hx h₀ h₁ hy

#print axioms nonlinear
#print axioms inverse
end ADM.Quantum.LatticeChart
