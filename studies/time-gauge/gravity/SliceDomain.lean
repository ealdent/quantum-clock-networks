import SliceGraph
import SliceWeak

/-! # A bounded weak velocity forces preservation of the energy domain -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {Y V : Op E} {t r a : ℝ}
  {x w : E}

variable {K : Hamiltonian E}

/-- Generator in the initial Hilbert space. It can vary with the instant,
including its domain. This hypothesis is only about differentiating U,
not about stability under the measured observable. -/
def Hamiltonian.At (K : Hamiltonian E) (U : ℝ → Op E) (t : ℝ) :=
  ∀ x : ↥K.D, HasDerivAt (fun s => U s x.val) ((-Complex.I) • U t (K.H x)) t

/-- A bounded Heisenberg observable, in a fixed physical trivialization.
Surjectivity is unnecessary for the infinitesimal argument. -/
structure Orbit (U : ℝ → Op E) (Y : Op E) (Z : ℝ → Op E) : Prop where
  self : IsSelfAdjoint Y
  inner : ∀ s x y, ⟪U s x,U s y⟫_ℂ = ⟪x,y⟫_ℂ
  inter : ∀ s, U s * Z s = Y * U s

theorem Orbit.form (ho : Orbit U Y Z) (t : ℝ) (x w : E) :
    ⟪x,Z t w⟫_ℂ = ⟪U t x,Y (U t w)⟫_ℂ := by
  rw [← ho.inner t,← ContinuousLinearMap.mul_apply,ho.inter,ContinuousLinearMap.mul_apply]

theorem Orbit.hermitian (ho : Orbit U Y Z) (t : ℝ) : IsSelfAdjoint (Z t) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪Z t x,y⟫_ℂ = ⟪x,Z t y⟫_ℂ
  rw [ho.form,← ho.inner t (Z t x),← ContinuousLinearMap.mul_apply,ho.inter,
    ContinuousLinearMap.mul_apply]
  exact ho.self.isSymmetric _ _

theorem Orbit.matrix_deriv (ho : Orbit U Y Z) (hk : K.At U t) (u x : ↥K.D) :
    HasDerivAt (fun s => ⟪u.val,Z s x.val⟫_ℂ)
      (Complex.I * (⟪K.H u,Z t x.val⟫_ℂ - ⟪u.val,Z t (K.H x)⟫_ℂ)) t := by
  have hz := (Y.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hk x)
  have hz' : HasDerivAt (fun s => Y (U s x.val)) (Y ((-Complex.I) • U t (K.H x))) t := hz
  simp_rw [ho.form]
  apply ((hk u).inner ℂ hz').congr_deriv
  rw [map_smul,inner_smul_left,inner_smul_right,map_neg,Complex.conj_I]
  ring

/-- The weak derivative forces domain preservation. It is obtained by
testing the defining maximality of the self-adjoint graph. -/
theorem Orbit.preserves (ho : Orbit U Y Z) (hk : K.At U t) (hd : WeakRate Z V t)
    (x : ↥K.D) :
    ∃ y : ↥K.D, y.val = Z t x.val ∧ K.H y = Z t (K.H x) - Complex.I • V x.val := by
  apply K.maximal
  intro u
  have e := (hd u.val x.val).unique (ho.matrix_deriv hk u x)
  rw [inner_sub_right,inner_smul_right,e,← mul_assoc,Complex.I_mul_I]
  ring
#print axioms Orbit.form
#print axioms Orbit.hermitian
#print axioms Orbit.matrix_deriv
#print axioms Orbit.preserves

end ADM.Slice
