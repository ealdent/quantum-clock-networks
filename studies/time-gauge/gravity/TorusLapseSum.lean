import TorusLapseCost

/-! # Summing shifts in the derivative norm, including passage of the gauge equations to the sum -/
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
open LatticeExact (sum_mean sum_three)
variable {ι : Type} {w : ι → ℝ} {r : ℝ} {u : ι → Data E} {v : Data E}

/-- A first spatial derivative of a unit-cost field still has pointwise bound one. -/
theorem sum_der {F : ι → Family E} {G : Family E} (hf : ∀ n, Cost (F n) (w n))
    (hw : Summable w) (s : E)
    (hv : ∀ x, HasSum (fun n => eval x (F n s)) (eval x (G s))) (x : Point) (k : I) :
    HasSum (fun n => eval x (chart.d k (F n s))) (eval x (chart.d k (G s))) := by
  have h (n : ι) (y : Point) : ‖eval y (chart.d k (F n s))‖ ≤ w n := by
    rw [Real.norm_eq_abs]
    exact ((hf n).d k).eval s y
  have d := hasDerivAt_tsum hw (fun n => hasDerivAt_axis k (F n s) x)
    (fun n y => h n (x + y • axis k)) (y₀ := 0) (hv _).summable 0
  have e (y : ℝ) := (hv (x + y • axis k)).tsum_eq
  simp_rw [e] at d
  have h' := d.unique (hasDerivAt_axis k (G s) x 0)
  simp only [zero_smul,add_zero] at h'
  rw [← h']
  exact (hw.of_norm_bounded (fun n => h n x)).hasSum

structure Values (u : ι → Data E) (v : Data E) : Prop where
  scalar : ∀ s x, HasSum (fun n => eval x ((u n).1 s)) (eval x (v.1 s))
  shift : ∀ s j x, HasSum (fun n => eval x ((u n).2 s j)) (eval x (v.2 s j))

theorem sum_budget (hu : ∀ n, Budget (u n) (w n)) (hw : HasSum w r) :
    ∃ v, Budget v r ∧ Values u v := by
  obtain ⟨f,hf,hs⟩ := cost_sum (X := fun n => (u n).1) (fun n => (hu n).scalar) hw
  choose X hx ht using fun j =>
    cost_sum (X := fun n s => (u n).2 s j) (fun n => (hu n).shift j) hw
  refine ⟨(f,fun s j => X j s),⟨hf,hx,?_,?_⟩,hs,fun s j x => ht j s x⟩
  · intro i j
    obtain ⟨g,hg,he⟩ := cost_sum (X := fun n s => chart.d i ((u n).2 s j))
      (fun n => (hu n).der i j) hw
    have eq : (fun s => chart.d i (X j s)) = g := by
      funext s
      apply eval_ext
      intro x
      exact (sum_der (F := fun n s => (u n).2 s j) (G := X j) (fun n => (hu n).shift j)
        hw.summable s (ht j s) x i).unique (he s x)
    change Cost (fun s => chart.d i (X j s)) r
    rw [eq]
    exact hg
  · intro s j
    have hz := sum_mean (a := fun n => (u n).2 s j) (b := X j s) (ht j s)
      hw.summable (fun n x => ((hu n).shift j).eval s x) 1
    simp only [one_mul,fun n => (hu n).mean s j] at hz
    exact hz.unique hasSum_zero

theorem Values.flat (hv : Values u v) (hu : ∀ n, Budget (u n) (w n)) (hw : Summable w)
    (s : E) (i j : I) (x : Point) :
    HasSum (fun n => eval x (flatPart (u n) s i j)) (eval x (flatPart v s i j)) := by
  have hd (i j : I) := sum_der (F := fun n s => (u n).2 s j) (G := fun s => v.2 s j)
    (fun n => (hu n).shift j) hw s (hv.shift s j) x i
  simp only [flat_entry,map_add,map_mul]
  exact ((hv.scalar s x).mul_right _).add ((hd i j).add (hd j i))

theorem Values.project (hv : Values u v) (hu : ∀ n, Budget (u n) (w n)) (hw : Summable w) :
    (∀ s x, HasSum (fun n => eval x ((projection (u n)).1 s)) (eval x ((projection v).1 s))) ∧
    ∀ s x j, HasSum (fun n => eval x ((projection (u n)).2 j s)) (eval x ((projection v).2 j s)) := by
  constructor
  · intro s x
    change HasSum (fun n => eval x (pair delta (flatPart (u n) s))) (eval x (pair delta (flatPart v s)))
    simp only [pair_delta,diag,map_sum]
    exact sum_three fun i => hv.flat hu hw s i i x
  · intro s x j
    change HasSum (fun n => eval x (divT chart (flatPart (u n) s) j))
      (eval x (divT chart (flatPart v s) j))
    simp only [divT,map_sum]
    exact sum_three fun i =>
      sum_der (F := fun n s => flatPart (u n) s i j) (G := fun s => flatPart v s i j)
        (fun n => (hu n).flat i j) (hw.mul_left 3) s (hv.flat hu hw s i j) x i

#print axioms sum_budget
#print axioms Values.project
theorem Budget.complete {M : ℝ} (X : ℕ → Data E)
    (hx : ∀ n, Budget (X n) (M*(1/2:ℝ)^n)) :
    ∃ z, Budget z (2*M) ∧ ∀ n, Budget (z - ∑ i ∈ Finset.range n, X i)
      (2*M*(1/2:ℝ)^n) := by
  have hb : HasSum (fun n : ℕ => M*(1/2:ℝ)^n) (2*M) := by
    convert (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left M
      using 1
    ring
  obtain ⟨z,hz,hs⟩ := sum_budget hx hb
  refine ⟨z,hz,fun n => ?_⟩
  have ht : HasSum (fun k : ℕ => M*(1/2:ℝ)^(k+n)) (2*M*(1/2:ℝ)^n) := by
    simpa only [pow_add,mul_assoc] using hb.mul_right ((1/2:ℝ)^n)
  obtain ⟨y,hy,hk⟩ := sum_budget (u := fun k => X (k+n)) (fun k => hx (k+n)) ht
  have e : z - ∑ i ∈ Finset.range n, X i = y := by
    apply Prod.ext
    · funext s
      apply eval_ext
      intro x
      simp only [Prod.fst_sub,Prod.fst_sum,Pi.sub_apply,Finset.sum_apply,map_sub,map_sum]
      exact ((hasSum_nat_add_iff' n).mpr (hs.scalar s x)).unique (hk.scalar s x)
    · funext s j
      apply eval_ext
      intro x
      simp only [Prod.snd_sub,Prod.snd_sum,Pi.sub_apply,Finset.sum_apply,map_sub,map_sum]
      exact ((hasSum_nat_add_iff' n).mpr (hs.shift s j x)).unique (hk.shift s j x)
  rw [e]
  exact hy

#print axioms Budget.complete

end ADM.Quantum.TorusLapse
