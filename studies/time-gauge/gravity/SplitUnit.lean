import SplitUnitOperator
import SlicePhaseBase

/-! # Unitary evolution for symmetric finite occupation cutoffs -/
noncomputable section
namespace ADM.SplitWick.FiniteCut
open Grid MvPolynomial
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2200
variable {β κ : Type}
open Recovery
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {I : Finset ((β × κ) →₀ ℕ)} {A : Op β κ}


/-- The sign of the bounded kick is chosen for Schrödinger evolution. -/
def flow (J : Poly β κ → H) (I : Finset ((β × κ) →₀ ℕ)) (A : Op β κ) (e t : ℝ) :
    Slice.Pair.Op H :=
  Slice.kick t ((e:ℂ) • (1 : Slice.Pair.Op H) - bounded J I A)

variable [CompleteSpace H]

theorem flow_law (hJ : Realizes J) (I : Finset ((β × κ) →₀ ℕ))
    (ha : ∀ p q, gram (A p) q = gram p (A q)) (e : ℝ) : Slice.GroupLaw (flow J I A e) where
  joint := by
    let Y := (e:ℂ) • (1 : Slice.Pair.Op H) - bounded J I A
    have hc : Continuous (fun t => Slice.kick t Y) :=
      continuous_iff_continuousAt.mpr fun t => (Slice.GroupLaw.phase_deriv Y t).continuousAt
    exact (hc.comp continuous_fst).clm_apply continuous_snd
  zero := Slice.GroupLaw.kick_zero _
  add := Slice.GroupLaw.kick_add _
  inner t := by
    have he : IsSelfAdjoint (e:ℂ) := Complex.conj_ofReal _
    exact Slice.kick_inner t ((he.smul (IsSelfAdjoint.one _)).sub (bounded_self hJ I ha))

/-- The orbit derivative exists in norm on the whole space. -/
theorem flow_derivative (J : Poly β κ → H) (I : Finset ((β × κ) →₀ ℕ)) (A : Op β κ)
    (e : ℝ) (x : H) :
    HasDerivAt (fun t => flow J I A e t x) (-Complex.I • (bounded J I A x - (e:ℂ) • x)) 0 := by
  let Y := (e:ℂ) • (1 : Slice.Pair.Op H) - bounded J I A
  have hd := ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 (Slice.GroupLaw.phase_deriv Y 0)
  rw [neg_smul,←smul_neg,neg_sub]
  simpa only [flow,Y,Function.comp_def,Slice.GroupLaw.kick_zero,one_mul,
    ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
    using hd

theorem generates (hJ : Realizes J) {A : ℕ → Op β κ} (hA : Energy.Symmetric A)
    (I : ℕ → Finset ((β × κ) →₀ ℕ)) (e : ℕ → ℝ) :
    Generates J (fun j => compress (I j) (A j)) e
      (fun j => flow J (I j) (A j) (e j)) where
  law j := flow_law hJ (I j) (hA j) (e j)
  core j u := by
    have hd := flow_derivative J (I j) (A j) (e j) (J u)
    rw [bounded_test hJ] at hd
    exact hd

theorem exists_generates (hJ : Realizes J) {A : ℕ → Op β κ} (hA : Energy.Symmetric A)
    (I : ℕ → Finset ((β × κ) →₀ ℕ)) (e : ℕ → ℝ) :
    ∃ U : ℕ → ℝ → Slice.Pair.Op H, Generates J (fun j => compress (I j) (A j)) e U :=
  ⟨_,generates hJ hA I e⟩

#print axioms flow
#print axioms flow_law
#print axioms flow_derivative
#print axioms generates
#print axioms exists_generates
end ADM.SplitWick.FiniteCut
