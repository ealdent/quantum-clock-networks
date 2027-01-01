import GowdyArealFreePhase

/-! # Free homogeneous Gowdy mode and Weyl covariance

The variable of the Lebesgue representation is momentum. A displacement
by a shifts the argument to p-a. The symmetric Weyl convention makes
the resulting Heisenberg shear exact, with no residual scalar phase.
-/
noncomputable section
namespace ADM.Gowdy.ArealFree
open History MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def arg (z : ℝ × ℝ) (p : ℝ) := z.2 * (p - z.1 / 2)

private theorem arg_cont (z : ℝ × ℝ) : Continuous (arg z) := by
  unfold arg
  fun_prop

def W (a b : ℝ) : Op (Kin E) :=
  (shift a).trans (multiply (arg (a,b)) (arg_cont (a,b)))

theorem W_ae (a b : ℝ) (x : Kin E) :
    ⇑(W a b x) =ᵐ[volume] fun p => Weyl.phase (b * (p - a / 2)) • x (p-a) := by
  refine (multiply_ae (arg (a,b)) (arg_cont (a,b)) (shift a x)).trans ?_
  filter_upwards [shift_ae a x] with p hp
  rw [hp]
  rfl

theorem W_shift (a : ℝ) (x : Kin E) : W a 0 x = shift a x := by
  apply Lp.ext
  filter_upwards [W_ae a 0 x,shift_ae a x] with p hp hq
  rw [hp,hq,zero_mul,Weyl.phase_zero,one_smul]

theorem W_mul (a b c d : ℝ) (x : Kin E) :
    W a b (W c d x) = Weyl.phase ((b*c-a*d)/2) • W (a+c) (b+d) x := by
  apply Lp.ext
  filter_upwards [W_ae a b (W c d x),Weyl.shift_ae a (W_ae c d x),
    Lp.coeFn_smul (Weyl.phase ((b*c-a*d)/2)) (W (a+c) (b+d) x),
    W_ae (a+c) (b+d) x] with p hp hq hr ht
  rw [hp,hq,hr,Pi.smul_apply,ht,smul_smul,smul_smul,← Weyl.phase_add,← Weyl.phase_add,
    sub_sub,sub_sub,show b * (p - a/2) + d * (p - (a+c/2)) =
      (b*c-a*d)/2 + (b+d) * (p-(a+c)/2) by ring]

theorem W_symm (a b : ℝ) : (W (E := E) a b).symm = W (-a) (-b) := by
  ext1 x
  apply (W a b).injective
  rw [LinearIsometryEquiv.apply_symm_apply,W_mul,show (b * -a - a * -b)/2 = 0 by ring,
    Weyl.phase_zero,one_smul,add_neg_cancel,add_neg_cancel,W_shift,shift_zero]

theorem W_lift (a b : ℝ) (V : Op E) (x : Kin E) :
    W a b (lift V x) = lift V (W a b x) := by
  apply Lp.ext
  filter_upwards [W_ae a b (lift V x),Weyl.shift_ae a (lift_ae V x),lift_ae V (W a b x),
    W_ae a b x] with p hp hq hr ht
  rw [hp,hq,hr,ht,map_smul]

theorem W_joint : Continuous (fun p : ℝ × ℝ × Kin E => W p.1 p.2.1 p.2.2) := by
  have h : Continuous (fun p : ℝ × ℝ × Kin E => ((p.1,p.2.1),shift p.1 p.2.2)) := by
    apply Continuous.prodMk (continuous_fst.prodMk continuous_snd.fst)
    exact (shift_joint (E := E)).comp (continuous_fst.prodMk continuous_snd.snd)
  have harg (p : ℝ) : Continuous (fun z => arg z p) := by
    unfold arg
    fun_prop
  have hc := (multiply_joint (E := E) arg arg_cont harg).comp h
  exact hc

/-- On scalar sections this is the existing scalar Weyl representation. -/
theorem W_scalar (a b : ℝ) : W (E := ℂ) a b = Weyl.W a b := by
  ext1 x
  apply Lp.ext
  exact (W_ae a b x).trans (Weyl.W_ae a b x).symm

/-- Conjugation by the free evolution acts on *all* Weyl displacements. -/
theorem egorov (t a b : ℝ) (x : Kin E) :
    U (-t) (W a b (U t x)) = W a (b+t*a) x := by
  apply Lp.ext
  filter_upwards [U_ae (-t) (W a b (U t x)),W_ae a b (U t x),
    Weyl.shift_ae a (U_ae t x),W_ae a (b+t*a) x] with p hp hq hr ht
  rw [hp,hq,hr,ht,smul_smul,smul_smul,← Weyl.phase_add,← Weyl.phase_add,
    show -(-t * p ^ 2 / 2) + b * (p - a / 2) + -(t * (p-a) ^ 2 / 2) =
      (b+t*a) * (p - a / 2) by ring]

theorem egorov_shift (t a : ℝ) (x : Kin E) :
    U (-t) (shift a (U t x)) = W a (t*a) x := by
  simpa only [W_shift,zero_add] using egorov t a 0 x

#print axioms W
#print axioms W_ae
#print axioms W_shift
#print axioms W_mul
#print axioms W_symm
#print axioms W_lift
#print axioms W_joint
#print axioms W_scalar
#print axioms egorov
#print axioms egorov_shift

end ADM.Gowdy.ArealFree
