import WickRadiusMoments
import ParityCayleyGroup
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus.Wick
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open ADM.Gowdy.Operator.Spectrum
open ADM.Gowdy.Operator.Spectrum.Occupation (Pattern vector word)

/-!
Non-analyticity at zero of the scalar vacuum characteristic function of
any unitary group with the required generator on the closed test graph.
The proof only uses its actual derivatives there, without a spectral
representation or an analyticity assumption on the generator.
-/

namespace Radius

/-- A complex-valued real analytic germ has summable Taylor terms at
some nonzero real displacement. -/
theorem analytic_terms {f : ℝ → ℂ} (hf : AnalyticAt ℝ f 0) :
    ∃ a : ℝ, a ≠ 0 ∧ Summable (fun n : ℕ =>
      ((a:ℂ)^n / (n.factorial:ℂ)) * iteratedDeriv n f 0) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨a,ha,hs⟩ := ((show ∀ᶠ a : ℝ in 𝓝[≠] 0, a ≠ 0 from self_mem_nhdsWithin).and
    (hp.eventually_hasSum.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨a,ha,hs.summable.congr ?_⟩
  obtain ⟨r,hpr⟩ := hp
  intro n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hpr.factorial_smul 1,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, one_smul,
    Complex.real_smul, Complex.ofReal_pow]

end Radius

variable (e : Catalog) (c t : ℝ) (B : Coeffs e) (h : Rapid e B) (hh : Hermitian e B)
  (V : ℝ → (↥(fixed e)) ≃ₗᵢ[ℂ] (↥(fixed e)))
  (hv : ParityCayley.Generates (closedOp e c t B h.decay) V)
include hh hv

theorem vacuum_overlap_deriv (n : ℕ) (s : ℝ) :
    iteratedDeriv n (fun r => ⟪state e c t, V r (state e c t)⟫_ℂ) s =
      (-Complex.I)^n * ⟪state e c t, V s (Radius.stateAt e c t B h n).val⟫_ℂ := by
  induction n generalizing s with
  | zero =>
    have hx : (Radius.stateAt e c t B h 0).val = state e c t := by
      rw [Radius.stateAt, pow_zero]
      exact vacuum_val _ _ _
    rw [iteratedDeriv_zero, pow_zero, one_mul, hx]
  | succ n ih =>
    have hg : ((Radius.stateAt e c t B h n).val, (Radius.stateAt e c t B h (n+1)).val) ∈
        (closedOp e c t B h.decay).graph :=
      powers_graph e c t B h hh (promote e c t (vacuum e c t)) n
    obtain ⟨x,hx,hy⟩ := (closedOp e c t B h.decay).mem_graph_iff.mp hg
    change x.val = (Radius.stateAt e c t B h n).val at hx
    change closedOp e c t B h.decay x = (Radius.stateAt e c t B h (n+1)).val at hy
    have hd := hv.derivative s x
    rw [hx, hy] at hd
    have ht := (HasDerivAt.inner ℂ (hasDerivAt_const s (state e c t)) hd).const_mul ((-Complex.I)^n)
    simp only [inner_zero_left, add_zero, inner_smul_right] at ht
    rw [iteratedDeriv_succ, funext ih, ht.deriv, pow_succ, mul_assoc]

theorem vacuum_overlap_not_analytic (g : Ordered e) (hg : B g allUp ≠ 0) :
    ¬ AnalyticAt ℝ (fun r => ⟪state e c t, V r (state e c t)⟫_ℂ) 0 := by
  intro han
  obtain ⟨a,ha,hs⟩ := Radius.analytic_terms han
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  have he := (hs.tendsto_atTop_zero.comp ht).norm
  have hn : (a:ℂ) * -Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) (neg_ne_zero.mpr Complex.I_ne_zero)
  have hf := vacuum_even_tendsto e c t B h hh g hg _ hn
  apply not_tendsto_nhds_of_tendsto_atTop hf ‖(0:ℂ)‖
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, vacuum_overlap_deriv e c t B h hh V hv, hv.zero]
  congr 1
  rw [mul_pow]
  ring

theorem vacuum_orbit_not_analytic (g : Ordered e) (hg : B g allUp ≠ 0) :
    ¬ AnalyticAt ℝ (fun r => V r (state e c t)) 0 := by
  intro hAn
  apply vacuum_overlap_not_analytic e c t B h hh V hv g hg
  exact (((innerSL ℂ (state e c t)).restrictScalars ℝ).analyticAt _).comp hAn

#print axioms vacuum_overlap_deriv
#print axioms vacuum_overlap_not_analytic
#print axioms vacuum_orbit_not_analytic

end ADM.Quantum.HJ.Flow.DeSitter.Torus.Wick
