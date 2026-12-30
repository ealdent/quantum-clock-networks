import ModularTime.Cluster
import ModularTime.Generator

/-! Simultaneously adjust a finite list of dates to restore the exact
mean. The input vectors to this correction can vary independently.
No change in the averaging law is required. -/
namespace ModularTime.Resolution
open Set Metric Filter Topology
open scoped BigOperators
noncomputable section
variable {I W : Type*} [Fintype I] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {U : ℝ → W →L[ℝ] W} {A : W →L[ℝ] W} {w : I → ℝ} {x : I → W}

abbrev Input (I W : Type*) := (I → ℝ) × (I → W)

def act (U : ℝ → W →L[ℝ] W) (p : Input I W) (i : I) := U (p.1 i) (p.2 i)
def mean (w : I → ℝ) (x : I → W) := ∑ i, w i • x i
def balance (U : ℝ → W →L[ℝ] W) (w : I → ℝ) (p : Input I W) :=
  (mean w (act U p), p.2)

def spanning (A : W →L[ℝ] W) (w : I → ℝ) (x : I → W) :=
  Function.Surjective (fun a : I → ℝ => ∑ i, w i • a i • A (x i))

omit [Fintype I] in
theorem act_at (e : U 0 = 1) (x : I → W) : act U (0,x) = x := by
  ext i
  simp [act,e]

theorem component (e : U 0 = 1) (d : HasStrictDerivAt U A 0)
    (x : I → W) (i : I) : ∃ D : Input I W →L[ℝ] W,
    HasStrictFDerivAt (fun p => act U p i) D (0,x) ∧
    ∀ p, D p = p.2 i + p.1 i • A (x i) := by
  let a : Input I W →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let b : Input I W →L[ℝ] W := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have ha : HasStrictFDerivAt U ((1 : ℝ →L[ℝ] ℝ).smulRight A) (a (0,x)) :=
    d.hasStrictFDerivAt
  refine ⟨_,(ha.comp (0,x) a.hasStrictFDerivAt).clm_apply b.hasStrictFDerivAt,fun p => ?_⟩
  simp [a,b,e]

theorem balance_onto (e : U 0 = 1) (d : HasStrictDerivAt U A 0)
    (v : spanning A w x) :
    ∃ D : Input I W →L[ℝ] W × (I → W), HasStrictFDerivAt (balance U w) D (0,x) ∧
      LinearMap.range D = ⊤ := by
  choose D der formula using component e d x
  let b := ContinuousLinearMap.snd ℝ (I → ℝ) (I → W)
  have h := (HasStrictFDerivAt.fun_sum (u := Finset.univ)
    (A := fun i p => w i • act U p i)
    (A' := fun i => w i • D i) (fun i _ => (der i).const_smul (w i))).prodMk b.hasStrictFDerivAt
  refine ⟨_,h,?_⟩
  rw [LinearMap.range_eq_top]
  rintro ⟨y,z⟩
  obtain ⟨a,g⟩ := v (y-mean w z)
  refine ⟨(a,z),Prod.ext ?_ rfl⟩
  change (∑ i, w i • D i) (a,z) = y
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,formula,
    smul_add, Finset.sum_add_distrib,g]
  exact add_sub_cancel _ _

theorem balance_open [CompleteSpace W] (e : U 0 = 1) (d : HasStrictDerivAt U A 0)
    (v : spanning A w x) :
    map (balance U w) (𝓝 (0,x)) = 𝓝 (mean w x,x) := by
  obtain ⟨D,f,g⟩ := balance_onto e d v
  simpa only [show balance U w (0,x) = (mean w x,x) by simp [balance,act_at e]]
    using f.map_nhds_eq_of_surj g

end
end ModularTime.Resolution
