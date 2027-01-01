import GowdyArealFourierLift

/-! # Hilbert-valued quarter rotation in momentum space

Transport the existing scalar Fourier operator. Its covariance holds on the
entire space, with the inverse transform producing the positive-position
translation under a positive momentum boost for forward free time.
-/
noncomputable section
namespace ADM.Gowdy.ArealFourier
open History MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Quarter rotation on the homogeneous coordinate alone. -/
def fourier : Op (Kin E) := transport Weyl.fourier

theorem fourier_tensor (f : Weyl.H) (v : E) :
    fourier (tensor f v) = tensor (Weyl.fourier f) v :=
  transport_tensor _ f v

theorem inverse_tensor (f : Weyl.H) (v : E) :
    fourier.symm (tensor f v) = tensor (Weyl.fourier.symm f) v := by
  rw [fourier,transport_symm,transport_tensor]

theorem fourier_scalar : fourier (E := ℂ) = Weyl.fourier := by
  have ht (f : Weyl.H) : tensor f (1:ℂ) = f := by
    apply Lp.ext
    filter_upwards [tensor_ae f (1:ℂ)] with p hp
    rw [hp,smul_eq_mul,mul_one]
  ext1 f
  simpa only [ht] using fourier_tensor f (1:ℂ)

theorem fourier_lift (V : Op E) (x : Kin E) :
    fourier (ArealFree.lift V x) = ArealFree.lift V (fourier x) :=
  transport_lift Weyl.fourier V x

theorem inverse_lift (V : Op E) (x : Kin E) :
    fourier.symm (ArealFree.lift V x) = ArealFree.lift V (fourier.symm x) := by
  rw [fourier,transport_symm,transport_lift]

theorem fourier_W (a b : ℝ) (x : Kin E) :
    fourier (ArealFree.W a b x) = ArealFree.W b (-a) (fourier x) := by
  refine LinearIsometryEquiv.congr_fun (tensor_ext
    (A := (ArealFree.W a b).trans fourier)
    (B := fourier.trans (ArealFree.W b (-a))) ?_) x
  intro f v
  simp only [LinearIsometryEquiv.trans_apply,W_tensor,fourier_tensor,Weyl.fourier_W]

theorem inverse_W (a b : ℝ) (x : Kin E) :
    fourier.symm (ArealFree.W a b x) = ArealFree.W (-b) a (fourier.symm x) := by
  apply fourier.injective
  rw [LinearIsometryEquiv.apply_symm_apply,fourier_W,neg_neg,
    LinearIsometryEquiv.apply_symm_apply]

theorem fourier_shift_ae (a : ℝ) (x : Kin E) :
    ⇑(fourier (shift a x)) =ᵐ[volume] fun p => Weyl.phase (-a * p) • fourier x p := by
  rw [← ArealFree.W_shift,fourier_W]
  simpa only [zero_div,sub_zero] using ArealFree.W_ae 0 (-a) (fourier x)

theorem inverse_shift_ae (a : ℝ) (x : Kin E) :
    ⇑(fourier.symm (shift a x)) =ᵐ[volume] fun p => Weyl.phase (a * p) • fourier.symm x p := by
  rw [← ArealFree.W_shift,inverse_W,neg_zero]
  simpa only [zero_div,sub_zero] using ArealFree.W_ae 0 a (fourier.symm x)

private theorem scalar_four (f : Weyl.H) :
    Weyl.fourier (Weyl.fourier (Weyl.fourier (Weyl.fourier f))) = f := by
  let F := Weyl.fourier
  refine Weyl.vacuum_total.induction (fun x => F (F (F (F x))) = x)
    (isClosed_eq (F.continuous.comp (F.continuous.comp (F.continuous.comp F.continuous)))
      continuous_id) ?_ ?_ ?_ ?_ f
  · simp
  · intro u v hu hv
    simp only [map_add,hu,hv]
  · intro c x hx
    simp only [map_smul,hx]
  · rintro ⟨a,b⟩
    simp only [F,Weyl.orbit,Weyl.fourier_W,Weyl.fourier_vacuum,neg_neg]

theorem fourier_four (x : Kin E) :
    fourier (fourier (fourier (fourier x))) = x := by
  refine tensor_induction (fun y => fourier (fourier (fourier (fourier y))) = y)
    (isClosed_eq (fourier.continuous.comp (fourier.continuous.comp
      (fourier.continuous.comp fourier.continuous))) continuous_id) ?_ ?_ x
  · intro u v hu hv
    simp only [map_add,hu,hv]
  · intro f v
    simp only [fourier_tensor,scalar_four]

omit [CompleteSpace E] in
private theorem U_shift (t b : ℝ) (x : Kin E) :
    ArealFree.U t (shift b x) = ArealFree.W b (-(t*b)) (ArealFree.U t x) := by
  simpa only [neg_neg,neg_mul,← ArealFree.U_add,neg_add_cancel,ArealFree.U_zero] using
    ArealFree.egorov_shift (-t) b (ArealFree.U t x)

theorem inverse_boost (t b : ℝ) (V : Op E) (x : Kin E) :
    fourier.symm (ArealFree.U t (ArealFree.lift V (shift b x))) =
      ArealFree.lift V (ArealFree.W (t*b) b (fourier.symm (ArealFree.U t x))) := by
  rw [ArealFree.U_lift,U_shift,inverse_lift,inverse_W,neg_neg]

theorem fourier_boost (t b : ℝ) (V : Op E) (x : Kin E) :
    fourier (ArealFree.U t (ArealFree.lift V (shift b x))) =
      ArealFree.lift V (ArealFree.W (-(t*b)) (-b) (fourier (ArealFree.U t x))) := by
  rw [ArealFree.U_lift,U_shift,fourier_lift,fourier_W]

omit [CompleteSpace E] in
private theorem norm_lift_W (a b : ℝ) (V : Op E) (x : Kin E) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      ‖ArealFree.lift V (ArealFree.W a b x) q‖ = ‖x (q-a)‖ := by
  filter_upwards [ArealFree.lift_ae V (ArealFree.W a b x),ArealFree.W_ae a b x] with q h k
  rw [h,k,LinearIsometryEquiv.norm_map,norm_smul,Weyl.phase_norm,one_mul]

/-- No moment or product-state restriction on the initial packet. -/
theorem inverse_boost_ae (t b : ℝ) (V : Op E) (x : Kin E) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      ‖fourier.symm (ArealFree.U t (ArealFree.lift V (shift b x))) q‖ =
        ‖fourier.symm (ArealFree.U t x) (q - t*b)‖ := by
  rw [inverse_boost]
  exact norm_lift_W _ _ _ _

theorem fourier_boost_ae (t b : ℝ) (V : Op E) (x : Kin E) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      ‖fourier (ArealFree.U t (ArealFree.lift V (shift b x))) q‖ =
        ‖fourier (ArealFree.U t x) (q + t*b)‖ := by
  rw [fourier_boost]
  simpa only [sub_neg_eq_add] using norm_lift_W (-(t*b)) (-b) V (fourier (ArealFree.U t x))

#print axioms fourier
#print axioms fourier_tensor
#print axioms inverse_tensor
#print axioms fourier_scalar
#print axioms fourier_lift
#print axioms inverse_lift
#print axioms fourier_W
#print axioms inverse_W
#print axioms fourier_shift_ae
#print axioms inverse_shift_ae
#print axioms fourier_four
#print axioms inverse_boost
#print axioms fourier_boost
#print axioms inverse_boost_ae
#print axioms fourier_boost_ae

end ADM.Gowdy.ArealFourier
