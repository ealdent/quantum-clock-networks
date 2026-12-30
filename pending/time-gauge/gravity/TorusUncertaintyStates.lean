import TorusUncertaintySum
import Mathlib.MeasureTheory.Measure.Support

/-! # Ensembles and sharpness of the asymptotic probability ceiling -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Expectation

/-- Countable mixtures can be recorded without specifying an orthogonal basis.
    Each weight is absorbed as its square root into the corresponding vector. -/
def mixed {ι : Type*} (v : ι → H) (hv : HasSum (fun i => ‖v i‖^2) 1) : Expectation H :=
  have hs (A : H →L[ℂ] H) : Summable (fun i => (⟪v i,A (v i)⟫_ℂ).re) := by
    refine Summable.of_norm_bounded (g:=fun i => ‖A‖ * ‖v i‖^2)
      (hv.summable.mul_left ‖A‖) fun i => ?_
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (A.le_opNorm (v i)) (norm_nonneg (v i))).trans_eq
      (by ring)
  { read :=
      { toFun := fun A => ∑' i, (⟪v i,A (v i)⟫_ℂ).re
        map_add' := by
          intro A B
          simp only [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
          exact (hs A).tsum_add (hs B)
        map_smul' := by
          intro r A
          simp only [RingHom.id_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
            inner_smul_right,Complex.re_ofReal_mul,smul_eq_mul,tsum_mul_left] }
    unit := by
      change (∑' i, (⟪v i,v i⟫_ℂ).re) = 1
      have e (i : ι) : (⟪v i,v i⟫_ℂ).re = ‖v i‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
      simp only [e,hv.tsum_eq]
    positive := fun _ h => tsum_nonneg (fun i => h (v i)) }

theorem mixed_law {ι : Type*} (v : ι → H) (hv : HasSum (fun i => ‖v i‖^2) 1)
    (A : Spectral H) {S : Set ℝ} (hS : MeasurableSet S) :
    (mixed v hv).read (A.cut S) = ∑' i, (A.law (v i)).real S := by
  change (∑' i, (⟪v i,A.cut S (v i)⟫_ℂ).re) = _
  simp only [A.test hS,A.mass _ hS]

def vector (ψ : H) (hψ : ‖ψ‖ = 1) : Expectation H :=
  mixed (fun _ : Unit => ψ) (by simp [hψ])

theorem vector_law (ψ : H) (hψ : ‖ψ‖ = 1) (A : Spectral H) {S : Set ℝ} (hS : MeasurableSet S) :
    (vector ψ hψ).read (A.cut S) = (A.law ψ).real S := by
  rw [vector,mixed_law _ _ _ hS,tsum_fintype]
  simp
end Expectation

variable {h a : ℝ} (W : Weyl H h)

/-- Every open position interval has nontrivial spectral support in any
    nonzero full Weyl representation. -/
theorem Weyl.localized [Nontrivial H] (hh : h ≠ 0) (ha : 0 < a) (x : ℝ) :
    ∃ ψ : H, ‖ψ‖ = 1 ∧ W.q.cut (window x a) ψ = ψ := by
  obtain ⟨v,hv⟩ := exists_ne (0:H)
  have hl : W.q.law v ≠ 0 := by
    intro e
    have he := W.q.total v
    rw [e,measureReal_def,Measure.coe_zero,Pi.zero_apply,ENNReal.toReal_zero] at he
    exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm))
  obtain ⟨y,hy⟩ := Measure.nonempty_support hl
  let r := (y-x)/h
  have he : y + (-h*r) = x := by unfold r; field_simp; ring
  have hn : 0 < W.q.law (W.U r v) (window x a) := by
    rw [W.shift,Measure.map_apply (by fun_prop) measurable_window]
    apply (Measure.mem_support_iff_forall _).mp hy
    have hn : window x a ∈ 𝓝 (y+(-h*r)) := by
      rw [he]
      exact Icc_mem_nhds (by linarith) (by linarith)
    exact (continuousAt_id (x:=y) |>.add_const (-h*r)) hn
  let ξ := W.q.cut (window x a) (W.U r v)
  have hξ : 0 < ‖ξ‖ := by
    have e := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
    rw [← measureReal_def,W.q.mass _ measurable_window] at e
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun z => e.ne' (by change ‖ξ‖^2 = 0; rw [z]; norm_num)))
  refine ⟨‖ξ‖⁻¹ • ξ,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hξ),inv_mul_cancel₀ hξ.ne']
  rw [← Complex.coe_smul,map_smul]
  exact congrArg (((‖ξ‖⁻¹:ℝ):ℂ) • ·) (W.q.repro measurable_window _)

theorem Weyl.sharp [Nontrivial H] (hh : h ≠ 0) (ha : 0 < a) (x p b : ℝ) :
    ∃ σ : Expectation H, 1 ≤ σ.read (W.q.cut (window x a)) + σ.read (W.p.cut (window p b)) := by
  obtain ⟨ψ,hψ,hq⟩ := W.localized hh ha x
  refine ⟨Expectation.vector ψ hψ,?_⟩
  rw [Expectation.vector_law _ _ _ measurable_window,W.q.mass _ measurable_window,
    hq,hψ,one_pow]
  exact le_add_of_nonneg_right ((Expectation.vector ψ hψ).probability W.p measurable_window).1

#print axioms Expectation.mixed_law
#print axioms Weyl.localized
#print axioms Weyl.sharp
end ADM.Quantum.TorusAtlas.Uncertainty
