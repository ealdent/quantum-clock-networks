import HalfVarianceLift
import ChernHilbertSpectrum

/-! # The uniform variance quotient

We use the general real-interval L² construction. Only the scalar
coordinate operator and polynomial density from that construction
enter this proof. The measure on the variance is a choice.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open TorusSpace MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Polynomial
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 235000

abbrev Band := Icc (0:ℝ) 1
abbrev μ : Measure Band := Chern.Hilbert.interval 0 1

instance uniform_probability : IsProbabilityMeasure μ :=
  ⟨by rw [μ,Chern.Hilbert.interval_total,sub_zero,ENNReal.ofReal_one]⟩

theorem full_support : μ.support = univ := Chern.Hilbert.interval_support zero_lt_one

abbrev Physical := Lp ℂ 2 μ

def rig : P →ₗ[ℂ] Physical := (Chern.Hilbert.realize μ).comp poly

theorem rig_ae (p : P) :
    ⇑(rig p) =ᵐ[μ] fun t => moment (Real.sqrt t.val) p := by
  refine (Chern.Hilbert.realize_ae μ (poly p)).trans (Eventually.of_forall fun t => ?_)
  exact poly_sqrt p t.property.1

theorem rig_one_ae : ⇑(rig 1) =ᵐ[μ] fun _ => 1 := by
  filter_upwards [rig_ae 1] with t h
  exact h.trans (moment_one _)

theorem rig_inner (p q : P) : ⟪rig p,rig q⟫_ℂ =
    ∫ t : Band, conj (moment (Real.sqrt t.val) p) * moment (Real.sqrt t.val) q ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rig_ae p,rig_ae q] with t hp hq
  rw [hp,hq,RCLike.inner_apply,mul_comm]

theorem rig_one : ‖rig 1‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),rig_inner]
  simp [moment_one]

theorem rig_dense : DenseRange rig := by
  intro x
  refine closure_mono ?_ ((Chern.Hilbert.realize_dense μ) x)
  rintro _ ⟨r,rfl⟩
  obtain ⟨p,rfl⟩ := poly_surjective r
  exact ⟨p,rfl⟩

theorem rig_eq (p q : P) : rig p = rig q ↔ poly p = poly q :=
  (Chern.Hilbert.realize_injective μ).eq_iff

theorem rig_zero_iff (p : P) : rig p = 0 ↔ ∀ a, moment a p = 0 := by
  simpa only [map_zero] using (rig_eq p 0).trans (poly_eq_iff p 0)

theorem rig_D (X : Vec R) (p : P) : rig (D X p) = 0 :=
  (rig_zero_iff _).mpr fun a => moment_D a X p

theorem rig_field (f : R) : rig (field f) = 0 :=
  (rig_zero_iff _).mpr fun a => moment_field a f

def pairing : P →ₛₗ[starRingEnd ℂ] P →ₗ[ℂ] ℂ where
  toFun p := (innerSL ℂ (rig p)).toLinearMap.comp rig
  map_add' p q := by
    apply LinearMap.ext
    intro r
    change ⟪rig (p+q),rig r⟫_ℂ = ⟪rig p,rig r⟫_ℂ + ⟪rig q,rig r⟫_ℂ
    rw [map_add,inner_add_left]
  map_smul' z p := by
    apply LinearMap.ext
    intro r
    change ⟪rig (z • p),rig r⟫_ℂ = conj z * ⟪rig p,rig r⟫_ℂ
    rw [map_smul,inner_smul_left]

theorem pairing_apply (p q : P) : pairing p q = ⟪rig p,rig q⟫_ℂ := rfl
theorem pairing_positive (p : P) : 0 ≤ (pairing p p).re :=
  inner_self_nonneg (𝕜:=ℂ) (x:=rig p)
theorem pairing_one : pairing 1 1 = 1 := by
  rw [pairing_apply,inner_self_eq_norm_sq_to_K,rig_one]
  simp

theorem pairing_D (X : Vec R) (p q : P) : pairing p (D X q) = 0 := by
  rw [pairing_apply,rig_D,inner_zero_right]

def quotientEquiv :=
  LinearMap.quotKerEquivOfSurjective (M:=P) (R:=ℂ) (M₂:=ℂ[X]) poly poly_surjective

def quotient := (Chern.Hilbert.realize μ).comp quotientEquiv.toLinearMap

theorem quotient_mk (p : P) :
    quotient (Submodule.Quotient.mk (R:=ℂ) (M:=P) p) = rig p := rfl

theorem quotient_dense : DenseRange quotient := by
  intro x
  refine closure_mono ?_ (rig_dense x)
  rintro _ ⟨p,rfl⟩
  exact ⟨Submodule.Quotient.mk (R:=ℂ) (M:=P) p,rfl⟩

theorem quotient_injective : Function.Injective quotient :=
  (Chern.Hilbert.realize_injective μ).comp quotientEquiv.injective

def V : Physical →L[ℂ] Physical := Chern.Hilbert.cs μ

theorem V_ae (x : Physical) : ⇑(V x) =ᵐ[μ] fun t => (t.val:ℂ) * x t :=
  Chern.Hilbert.cs_ae μ x

theorem V_selfAdjoint : IsSelfAdjoint V := Chern.Hilbert.cs_selfAdjoint μ

theorem V_norm : ‖V‖ = 1 := by
  simpa only [abs_zero,abs_one,max_eq_right zero_le_one] using
    Chern.Hilbert.interval_norm (a:=0) (b:=1) zero_lt_one

theorem V_spectrum : spectrum ℂ V = Complex.ofReal '' Band :=
  Chern.Hilbert.interval_spectrum zero_lt_one

theorem V_no_eigen (x : Physical) (hx : x ≠ 0) (z : ℂ) : V x ≠ z • x :=
  Chern.Hilbert.no_eigenvector μ x hx z

theorem V_directional {f : R} (hf : B f f = 1) (p : P) : V (rig p) = rig (directional hf p) := by
  rw [V,rig,LinearMap.comp_apply,LinearMap.comp_apply,poly_directional,Chern.Hilbert.cs_realize]

theorem V_rig (p : P) : V (rig p) = rig (liftVar p) := V_directional unit_B p

theorem pairing_liftVar (p q : P) : pairing (liftVar p) q = pairing p (liftVar q) := by
  rw [pairing_apply,pairing_apply,← V_rig,← V_rig]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp V_selfAdjoint) _ _

theorem lifted_commutator (X : Vec R) (p : P) :
    rig (D X (liftVar p) - liftVar (D X p)) = 0 := by
  rw [map_sub,rig_D,← V_rig,rig_D,map_zero,sub_self]

#print axioms rig_inner
#print axioms rig_one
#print axioms rig_zero_iff
#print axioms rig_D
#print axioms pairing_positive
#print axioms quotient_dense
#print axioms quotient_injective
#print axioms V_spectrum
#print axioms V_selfAdjoint
#print axioms V_no_eigen
#print axioms V_directional
#print axioms pairing_liftVar
#print axioms lifted_commutator
end ADM.Quantum.HalfFock.Variance
