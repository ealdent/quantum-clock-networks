import TorusSharpFlowInvariant
import TorusUnitaryDuhamel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Propagation of a closed relation under a triangular Schrödinger equation

The second component is given by variation of constants. The closed relation
need not be the graph of a bounded operator, or even single-valued.
-/
noncomputable section
namespace ADM.Quantum.Sharp
open Set
attribute [local instance] TorusUnitary.Path.realE
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : TorusUnitary.Path E) (κ s : ℝ) (B : ℝ → E →L[ℂ] E)

/-- The forced second component, with the integral taken in the frame at time `s`. -/
def pairSecond (x y : E) (t : ℝ) : E :=
  A.U κ s t (y + ∫ r in s..t, A.U κ r s (B r (A.U κ s r x)))

theorem pairSecond_self (x y : E) : pairSecond A κ s B x y s = y := by
  rw [pairSecond, intervalIntegral.integral_same, add_zero, A.U_self]
  rfl

theorem pairSecond_hasDerivAt (hB : Continuous B) (x y : E) (t : ℝ) :
    HasDerivAt (pairSecond A κ s B x y)
      (A.generator κ t (pairSecond A κ s B x y t) + B t (A.U κ s t x)) t := by
  let f (r : ℝ) := A.U κ r s (B r (A.U κ s r x))
  have hf : Continuous f := (A.U_reverse_continuous κ s).clm_apply
    (hB.clm_apply ((A.U_continuous κ s).clm_apply continuous_const))
  have hi := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable s t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hd := (L.hasFDerivAt.comp_hasDerivAt t (A.U_derivative κ s t)).clm_apply
    (hi.const_add y)
  change HasDerivAt (pairSecond A κ s B x y)
    (A.generator κ t (pairSecond A κ s B x y t) +
      A.U κ s t (A.U κ t s (B t (A.U κ s t x)))) t at hd
  rwa [A.U_inverse] at hd

/-- The coefficient is bounded only between the two endpoints, in either order. -/
theorem pairSecond_bound (x y : E) (t C : ℝ) (hC : ∀ r ∈ uIcc s t, ‖B r‖ ≤ C) :
    ‖pairSecond A κ s B x y t - A.U κ s t y‖ ≤ |t - s| * C * ‖x‖ := by
  rw [pairSecond, ← map_sub, add_sub_cancel_left, A.U_norm, mul_assoc, mul_comm |t - s|]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  rw [A.U_norm]
  exact ((B r).le_of_opNorm_le (hC r (uIoc_subset_uIcc hr)) _).trans_eq
    (congrArg (C * ·) (A.U_norm κ s r x))

/-- The explicit pair remains in any closed submodule preserved by the block generator. -/
theorem pairSecond_mem (G : Submodule ℂ (E × E)) (hG : IsClosed (G : Set (E × E)))
    (A : TorusUnitary.Path E) (κ s : ℝ) (B : ℝ → E →L[ℂ] E) (hB : Continuous B)
    (hinv : ∀ t : ℝ, ∀ v ∈ G, (A.generator κ t v.1, A.generator κ t v.2 + B t v.1) ∈ G)
    {x y : E} (hxy : (x, y) ∈ G) (t : ℝ) :
    (A.U κ s t x, pairSecond A κ s B x y t) ∈ G := by
  let p := ContinuousLinearMap.fst ℂ E E
  let q := ContinuousLinearMap.snd ℂ E E
  let L (r : ℝ) := ((A.generator κ r).comp p).prod
    (((A.generator κ r).comp q) + (B r).comp p)
  have hL : Continuous L := by
    have ha := A.generator_continuous κ
    exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℂ) (E := E × E) (F := E) (G := E) ℂ).continuous.comp
      ((ha.clm_comp (continuous_const (y := p))).prodMk
        ((ha.clm_comp (continuous_const (y := q))).add (hB.clm_comp (continuous_const (y := p)))))
  let R := ContinuousLinearMap.restrictScalarsL ℂ (E × E) (E × E) ℝ ℝ
  refine mem_of_invariant_ode (G.restrictScalars ℝ) hG (R ∘ L) (R.continuous.comp hL)
    hinv (z := fun r => (A.U κ s r x, pairSecond A κ s B x y r)) (fun r => ?_) (s := s) ?_ t
  · exact (A.U_solves κ s x r (mem_univ _)).prodMk (pairSecond_hasDerivAt A κ s B hB x y r)
  · change (A.U κ s s x, pairSecond A κ s B x y s) ∈ G
    rw [A.U_self, ContinuousLinearMap.one_apply, pairSecond_self]
    exact hxy

/-- The same global trajectory satisfies the relation, the equation and the bound. -/
theorem propagate_pair_bound (G : Submodule ℂ (E × E)) (hG : IsClosed (G : Set (E × E)))
    (A : TorusUnitary.Path E) (κ s : ℝ) (B : ℝ → E →L[ℂ] E) (hB : Continuous B)
    (hinv : ∀ t : ℝ, ∀ v ∈ G, (A.generator κ t v.1, A.generator κ t v.2 + B t v.1) ∈ G)
    {x y : E} (hxy : (x, y) ∈ G) :
    ∃ Y : ℝ → E, Y s = y ∧ ∀ t, (A.U κ s t x, Y t) ∈ G ∧
      HasDerivAt Y (A.generator κ t (Y t) + B t (A.U κ s t x)) t ∧
      ∀ C : ℝ, (∀ r ∈ uIcc s t, ‖B r‖ ≤ C) → ‖Y t - A.U κ s t y‖ ≤ |t - s| * C * ‖x‖ :=
  ⟨pairSecond A κ s B x y, pairSecond_self A κ s B x y, fun t =>
    ⟨pairSecond_mem G hG A κ s B hB hinv hxy t, pairSecond_hasDerivAt A κ s B hB x y t,
      pairSecond_bound A κ s B x y t⟩⟩

/-- Global pair propagation with no uniform bound on the forcing path. -/
theorem propagate_pair (G : Submodule ℂ (E × E)) (hG : IsClosed (G : Set (E × E)))
    (A : TorusUnitary.Path E) (κ s : ℝ) (B : ℝ → E →L[ℂ] E) (hB : Continuous B)
    (hinv : ∀ t : ℝ, ∀ v ∈ G, (A.generator κ t v.1, A.generator κ t v.2 + B t v.1) ∈ G)
    {x y : E} (hxy : (x, y) ∈ G) :
    ∃ Y : ℝ → E, Y s = y ∧ ∀ t, (A.U κ s t x, Y t) ∈ G ∧
      HasDerivAt Y (A.generator κ t (Y t) + B t (A.U κ s t x)) t := by
  obtain ⟨Y, hY, h⟩ := propagate_pair_bound G hG A κ s B hB hinv hxy
  exact ⟨Y, hY, fun t => ⟨(h t).1, (h t).2.1⟩⟩

#print axioms pairSecond_self
#print axioms pairSecond_hasDerivAt
#print axioms pairSecond_bound
#print axioms pairSecond_mem
#print axioms propagate_pair_bound
#print axioms propagate_pair

end ADM.Quantum.Sharp
