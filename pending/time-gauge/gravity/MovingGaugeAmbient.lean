import MovingGaugeDomain

/-! # Test the Jacobian in the base Hilbert norm

Whitening the covariance is essential in the Gaussian exponent. The
determinants, in contrast, survive a change of basis. -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure E} {O : Set E} {K : E → H} {J M B : ℝ}

private theorem conjugate_det {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V ≃L[ℝ] V) (D T : V →L[ℝ] V) (h : ∀ x, a (D x) = T (a x)) :
    D.det = T.det := by
  have he := LinearMap.det_conj D.toLinearMap a.toLinearEquiv
  refine he.symm.trans ?_
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro x
  change a (D (a.symm x)) = T x
  rw [h,a.apply_symm_apply]

private theorem ambient_det {n : ℕ}
    (a : White n ≃L[ℝ] White n) (D T : White n →L[ℝ] White n)
    (h : ∀ x, a (D x) = T (a x)) :
    1 - ∑ i, ‖T (EuclideanSpace.basisFun (Fin n) ℝ i)‖^2 ≤
      |(ContinuousLinearMap.id ℝ _ + D).det| * |(ContinuousLinearMap.id ℝ _ - D).det| := by
  let I := ContinuousLinearMap.id ℝ (White n)
  rw [conjugate_det a (I+D) (I+T) (by intro x; simp only [I,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply,map_add,h])]
  rw [conjugate_det a (I-D) (I-T) (by intro x; simp only [I,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply,map_sub,h])]
  exact paired_clm (EuclideanSpace.basisFun (Fin n) ℝ) T

/-- Coordinates of the same block before whitening. The scale need not
have a uniformly bounded inverse as the block grows. -/
structure Display (W : Window μ H J) (j : H →L[ℝ] E) where
  S : E →L[ℝ] White W.n
  T : White W.n →L[ℝ] E
  a : White W.n ≃L[ℝ] White W.n
  proj : ∀ x, ‖S x‖ ≤ ‖x‖
  incl : ∀ z, ‖T z‖ ≤ ‖z‖
  read : ∀ x, a (W.R x) = S (j x)
  write : ∀ z, W.L z = T (a z)

/-- Strong norm only on the values, and a strictly contracting shift in
the base norm. No derivative of K in the stronger space is requested. -/
structure Ambient (j : H →L[ℝ] E) (O : Set E) (K : E → H) (B : ℝ) : Prop where
  patch : MeasurableSet O
  measurable : Measurable K
  bound : ∀ x ∈ O, ‖K x‖ ≤ B
  lip : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → ‖j (K x) - j (K y)‖ < ‖x-y‖
  deriv : ∀ x ∈ O, HasFDerivAt (j ∘ K) (fderiv ℝ (j ∘ K) x) x

variable {j : H →L[ℝ] E} {W : Window μ H J} {d : ℝ}

/-- Bounds on ordinary, unwhitened columns. -/
def Columns (P : Display W j) (O : Set E) (K : E → H) (d : ℝ) : Prop :=
  ∀ x ∈ O, ∑ i, ‖fderiv ℝ (j ∘ K) x (P.T (EuclideanSpace.basisFun (Fin W.n) ℝ i))‖^2 ≤ d

theorem Display.bound (P : Display W j) (h : Ambient j O K B) (hd : d < 1)
    (hc : Columns P O K d)
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (t : ℝ) :
    2*t * (∫ x in O, f (W.corrected K x) ∂μ) ≤
      price B d * (∫ x, f x^2 ∂μ) + t^2 := by
  refine W.fold h.patch h.measurable hf hb t ?_
  intro y
  letI := W.prob
  let φ (z : White W.n) := y + W.L z
  let κ (z : White W.n) := W.R (K (φ z))
  have hφ : Measurable φ := (show Continuous φ by unfold φ; fun_prop).measurable
  have hinj (x : White W.n) (hx : x ∈ φ ⁻¹' O) (z : White W.n) (hz : z ∈ φ ⁻¹' O)
      (he : ‖P.a (x-z)‖ = ‖P.a (κ x - κ z)‖) : x = z := by
    by_cases h' : φ x = φ z
    · have hk : κ x = κ z := by unfold κ; rw [h']
      rw [hk,sub_self,map_zero,norm_zero,norm_eq_zero] at he
      exact sub_eq_zero.mp (P.a.injective (he.trans (map_zero P.a).symm))
    have h₁ : ‖φ x - φ z‖ ≤ ‖P.a (x-z)‖ := by
      unfold φ
      rw [add_sub_add_left_eq_sub,← map_sub,P.write]
      exact P.incl _
    have h₂ : ‖P.a (κ x - κ z)‖ < ‖φ x - φ z‖ := by
      unfold κ
      rw [map_sub,P.read,P.read,← map_sub]
      exact (P.proj _).trans_lt (h.lip _ hx _ hz h')
    exact False.elim (h₂.not_ge (h₁.trans_eq he))
  have hp : Set.InjOn (fun z => z + κ z) (φ ⁻¹' O) := by
    intro x hx z hz he
    apply hinj x hx z hz
    have hsub : x-z = κ z - κ x := sub_eq_sub_iff_add_eq_add.mpr (by dsimp only at he; rw [he,add_comm z])
    rw [hsub,map_sub,map_sub,norm_sub_rev]
  have hm : Set.InjOn (fun z => z - κ z) (φ ⁻¹' O) := by
    intro x hx z hz he
    apply hinj x hx z hz
    have hsub : x-z = κ x - κ z := by
      dsimp only at he
      exact sub_eq_sub_iff_add_eq_add.mpr ((sub_eq_sub_iff_add_eq_add.mp he).trans (add_comm _ _))
    rw [hsub]
  let D (z : White W.n) := P.a.symm.toContinuousLinearMap.comp
    (P.S.comp ((fderiv ℝ (j ∘ K) (φ z)).comp W.L))
  have hD (z : White W.n) (hz : z ∈ φ ⁻¹' O) : HasFDerivAt κ (D z) z := by
    have hκ : κ = P.a.symm ∘ P.S ∘ (j ∘ K) ∘ φ := by
      funext x
      exact P.a.injective ((P.read _).trans (P.a.apply_symm_apply _).symm)
    rw [hκ]
    exact P.a.symm.toContinuousLinearMap.hasFDerivAt.comp z (P.S.hasFDerivAt.comp z
      ((h.deriv (φ z) hz).comp z (W.L.hasFDerivAt.const_add y)))
  have hj (z : White W.n) (hz : z ∈ φ ⁻¹' O) : 1-d ≤
      |(ContinuousLinearMap.id ℝ _ + D z).det| * |(ContinuousLinearMap.id ℝ _ - D z).det| := by
    let T := P.S.comp ((fderiv ℝ (j ∘ K) (φ z)).comp P.T)
    have ht (u : White W.n) : P.a (D z u) = T (P.a u) := by
      change P.a (P.a.symm (P.S (fderiv ℝ (j ∘ K) (φ z) (W.L u)))) = _
      rw [P.a.apply_symm_apply,P.write]
      rfl
    refine (sub_le_sub_left (le_trans ?_ (hc (φ z) hz)) 1).trans (ambient_det P.a (D z) T ht)
    exact Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (P.proj _) 2
  have hF := finite_of_det W.white (hφ h.patch)
    (W.R.continuous.measurable.comp (h.measurable.comp hφ)) hD hp hm hd
    (fun z hz => (W.project _).trans (h.bound (φ z) hz)) hj (hf.comp hφ) (fun _ => hb _) t
  simpa only [Window.corrected,Function.comp_apply,φ,κ,map_add,add_assoc] using hF

theorem Series.ambient [IsFiniteMeasure μ] (G : Series μ j J) (P : ∀ n, Display (G.W n) j)
    (h : Ambient j O K B) (hd : d < 1) (hc : ∀ n, Columns (P n) O K d) :
    Dual μ (imageLaw μ O j K) (price B d) :=
  G.limit_dual h.measurable fun n _ hf _ hb t => (P n).bound h hd (hc n) hf hb t

#print axioms ambient_det
#print axioms Display.bound
#print axioms Series.ambient
end ADM.MovingGauge
