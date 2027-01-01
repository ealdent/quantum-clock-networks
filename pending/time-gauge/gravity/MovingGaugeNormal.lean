import MovingGaugeMeter

/-! # The spatial response to a lapse gradient

Use real smooth directions χₖ ∂ⱼf eᵢ for the finite spatial sums.
Positive semidefinite coefficient arrays suffice at every finite stage.
Only the limiting inverse metric must be positive definite. -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Slice.Pair
variable {X Ω : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Ω → Measure X} [∀ z, IsProbabilityMeasure (ν z)]
    {x : Lp ℂ 2 μ} {f : C(X,ℝ)}
    {ι : Type} [Fintype ι]

abbrev Component := Fin 3

def quad (q : Component → Component → ℝ) (v : Component → ℝ) :=
  ∑ i, ∑ j, q i j * (v i * v j)

def interpolate (a : Component × Component × ι → Ω → ℝ) (χ : ι → X → ℝ)
    (z : Ω) (p : X) (i j : Component) : ℝ :=
  ∑ k, a (i,j,k) z * χ k p

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Ω] in
theorem quad_interpolate (a : Component × Component × ι → Ω → ℝ) (χ : ι → X → ℝ)
    (z : Ω) (p : X) (v : Component → ℝ)
    (ha : ∀ k, 0 ≤ quad (fun i j => a (i,j,k) z) v) (hc : ∀ k, 0 ≤ χ k p) :
    0 ≤ quad (interpolate a χ z p) v := by
  have he : quad (interpolate a χ z p) v =
      ∑ k, quad (fun i j => a (i,j,k) z) v * χ k p := by
    simp only [quad,interpolate,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [he]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (hc k)

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem work_eq_quad {m : C(X,ℝ) →L[ℝ] Op (Lp ℂ 2 μ)}
    (d : Component × Component × ι → Smear m f x)
    (a : Component × Component × ι → Ω → ℝ) (χ : ι → X → ℝ)
    (v : X → Component → ℝ)
    (hd : ∀ i j k p, (d (i,j,k)).b p = χ k p * (v p i * v p j))
    (z : Ω) (p : X) :
    Smear.work d a z p = quad (interpolate a χ z p) (v p) := by
  simp only [Smear.work,Fintype.sum_prod_type,quad,interpolate,Finset.sum_mul,hd,mul_assoc]

variable [∀ z, (ν z).IsOpenPosMeasure] {I : ℕ → Type} [∀ n, Fintype (I n)]

/-- No convergence to a normal bracket on the two form tests, even
when neither normal product is defined. Inputs are the measured kernel,
the transported smearings, and the classical positive approximants. -/
theorem no_normal (h : Observable ν) (hx : x ≠ 0)
    (d : ∀ n, Component × Component × I n → Smear (h.meter μ) f x)
    (a : ∀ n, Component × Component × I n → Ω → ℝ)
    (χ : ∀ n, I n → X → ℝ) (v : X → Component → ℝ)
    (hv : ∀ i, Continuous fun p => v p i) (hne : ∃ p, v p ≠ 0)
    (hd : ∀ n i j k p, (d n (i,j,k)).b p = χ n k p * (v p i * v p j))
    (ha : ∀ n i, ⇑(d n i).weight =ᵐ[μ] fun z => (a n i z:ℂ) * x z)
    (hc : ∀ n k p, 0 ≤ χ n k p)
    (hp : ∀ᵐ z ∂μ, ∀ n k w, 0 ≤ quad (fun i j => a n (i,j,k) z) w)
    (q : Ω → X → Component → Component → ℝ)
    (hq : ∀ᵐ z ∂μ, ∀ i j, Continuous fun p => q z p i j)
    (he : ∀ᵐ z ∂μ, ∀ p w, w ≠ 0 → 0 < quad (q z p) w)
    (hl : ∀ᵐ z ∂μ, ∀ p i j, Tendsto (fun n => interpolate (a n) (χ n) z p i j)
      atTop (𝓝 (q z p i j)))
    (u w : Lp ℂ 2 μ) :
    ¬ Tendsto (fun n => ∑ i, (d n i).value) atTop (𝓝 (normalForm (h.meter μ f) u w)) := by
  apply Smear.no_limit d a (h.reads μ) (h.self μ f) hx ha _ _
    (normalForm_real (h.self μ f) u w)
  · filter_upwards [hp] with z hz
    intro n p
    rw [work_eq_quad (d n) (a n) (χ n) v (hd n)]
    exact quad_interpolate _ _ _ _ _ (fun k => hz n k _) (fun k => hc n k p)
  · filter_upwards [hq,he,hl] with z hq he hl
    have hr : Continuous (fun p => quad (q z p) (v p)) :=
      continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (hq i j).mul ((hv i).mul (hv j))
    refine ⟨⟨_,hr⟩,?_,?_⟩
    · obtain ⟨p,hp⟩ := hne
      exact ⟨p,he p (v p) hp⟩
    · intro p
      simp_rw [fun n => work_eq_quad (d n) (a n) (χ n) v (hd n) z p]
      exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
        (hl p i j).mul_const (v p i * v p j)

#print axioms quad_interpolate
#print axioms work_eq_quad
#print axioms no_normal
end ADM.MovingGauge
