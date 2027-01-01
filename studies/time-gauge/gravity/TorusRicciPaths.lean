import TorusRicciObservers

/-! # The gravitational reading bounds proper time on every causal track -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}


variable {γ : ℝ → State} {ε p : ℝ} {j : Fin 5} {r t : ℝ}

private theorem finite_continuous {f : I → ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (h : ∀ i, ContinuousWithinAt (f i) S x) :
    ContinuousWithinAt (fun y => ∑ i, f i y) S x := by
  simp only [I,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

def speed (b : Gauge u) (γ : ℝ → State) (e : Event) (w : Tangent) :=
  Real.sqrt (-line b (γ e.1) e.2 w w)

private theorem speed_continuous (h : Clock u j p ε γ) (b : Gauge u)
    {α : ℝ → Event} {V : ℝ → Tangent} {S : Set ℝ} {y : ℝ}
    (ht : (α y).1 ∈ Ioo (-ε) ε) (hα : ContinuousWithinAt α S y)
    (hv : ContinuousWithinAt V S y) :
    ContinuousWithinAt (fun z => speed b γ (α z) (V z)) S y := by
  have hs := (h.adm b ht).regular
  have hv₂ (i : I) : ContinuousWithinAt (fun z => (V z).2 i) S y :=
    continuousWithinAt_pi.mp hv.snd i
  have hx (i : I) : ContinuousWithinAt (fun z => spatial b (γ (α z).1) (α z).2 (V z) i) S y := by
    simp only [spatial_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (hv₂ i).add (hv.fst.mul ((hs.shift i (α y).2).continuousAt.comp_continuousWithinAt (f := α) (x := y) hα))
  have hN : ContinuousWithinAt (fun z => eval (α z).2 (b.N (γ (α z).1))) S y :=
    (hs.lapse (α y).2).continuousAt.comp_continuousWithinAt (f := α) (x := y) hα
  simp only [speed,line_eq,Matrix.mulVec,dotProduct,atPoint,Matrix.of_apply]
  refine ContinuousWithinAt.sqrt (ContinuousWithinAt.neg
    ((((hN.pow 2).neg.mul hv.fst).mul hv.fst).add ?_))
  refine finite_continuous (fun i => (hx i).mul (finite_continuous (fun k => ?_)))
  exact ((hs.metric i k (α y).2).continuousAt.comp_continuousWithinAt (f := α) (x := y) hα).mul (hx k)

/-- Arbitrarily parameterized future-directed causal curves in the patch.
Equality requires zero spatial velocity everywhere, including the endpoints. -/
theorem longest (h : Clock u j p ε γ) (b : Gauge u)
    (hrt : r < t) (α : ℝ → Event) (V : ℝ → Tangent)
    (hd : ∀ y ∈ Icc r t, HasDerivAt α (V y) y)
    (hv : ContinuousOn V (Icc r t))
    (hi : ∀ y ∈ Icc r t, (α y).1 ∈ Ioo (-ε) ε)
    (hf : ∀ y ∈ Icc r t, 0 < (V y).1)
    (hc : ∀ y ∈ Icc r t, line b (γ (α y).1) (α y).2 (V y) (V y) ≤ 0) :
    (∫ y in r..t, speed b γ (α y) (V y)) ≤ timeField u γ (α t) - timeField u γ (α r) ∧
    ((∫ y in r..t, speed b γ (α y) (V y)) = timeField u γ (α t) - timeField u γ (α r) ↔
      ∀ y ∈ Icc r t, (V y).2 = 0) := by
  let rate (y : ℝ) := fderiv ℝ (timeField u γ) (α y) (V y)
  let lengthRate (y : ℝ) := speed b γ (α y) (V y)
  have hL : ContinuousOn lengthRate (Icc r t) := fun y hy =>
    speed_continuous h b (hi y hy) (hd y hy).continuousAt.continuousWithinAt (hv y hy)
  have hR : ContinuousOn rate (Icc r t) := by
    intro y hy
    have h₁ : ContDiffAt ℝ ∞ (timeField u γ) (α y) := smooth h (hi y hy) (α y).2
    exact ((h₁.fderiv_right (m := 0) (by simp)).continuousAt.comp_continuousWithinAt
      (hd y hy).continuousAt.continuousWithinAt).clm_apply (hv y hy)
  have he : (∫ y in r..t, rate y) = timeField u γ (α t) - timeField u γ (α r) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := timeField u γ ∘ α) ?_ (hR.intervalIntegrable_of_Icc hrt.le)
    rw [uIcc_of_le hrt.le]
    intro y hy
    have h₁ : ContDiffAt ℝ ∞ (timeField u γ) (α y) := smooth h (hi y hy) (α y).2
    exact (h₁.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y (hd y hy)
  have hh (y) (hy : y ∈ Icc r t) :
      lengthRate y ≤ rate y ∧ (lengthRate y = rate y ↔ (V y).2 = 0) :=
    causal h b (hi y hy) (α y).2 (hf y hy) (hc y hy)
  rw [← he]
  refine ⟨intervalIntegral.integral_mono_on hrt.le (hL.intervalIntegrable_of_Icc hrt.le)
    (hR.intervalIntegrable_of_Icc hrt.le) (fun y hy => (hh y hy).1),?_⟩
  constructor
  · intro heq y hy
    by_contra hn
    apply ne_of_lt _ heq
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hrt hL hR (fun x hx => (hh x (Ioc_subset_Icc_self hx)).1)
      ⟨y,hy,lt_of_le_of_ne (hh y hy).1 (mt (hh y hy).2.mp hn)⟩
  · intro hz
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hrt.le]
    exact fun y hy => (hh y hy).2.mpr (hz y hy)

#print axioms longest
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
