import HJPointwise
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Sampling the polynomial waves in an ordinary L² space

No topology or sigma-algebra on the full configuration set is required.
Only the sampled polynomial observables have to belong to L².
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open MeasureTheory Filter
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω]

structure Sampling (μ : Measure Ω) where
  q : Ω → Q
  mem : ∀ p : Wave, MemLp (fun w => p.val (q w)) 2 μ

namespace Sampling
variable {μ : Measure Ω} (s : Sampling μ)

def embed : Wave →ₗ[ℂ] Lp ℂ 2 μ where
  toFun p := (s.mem p).toLp _
  map_add' p r := MemLp.toLp_add (s.mem p) (s.mem r)
  map_smul' c p := MemLp.toLp_const_smul c (s.mem p)

theorem embed_ae (p : Wave) : ⇑(s.embed p) =ᵐ[μ] fun w => p.val (s.q w) :=
  (s.mem p).coeFn_toLp

theorem embed_ne (hμ : μ ≠ 0) {p : Wave} (hp : ∀ z, p.val z ≠ 0) :
    s.embed p ≠ 0 := by
  intro h
  haveI : (ae μ).NeBot := ae_neBot.mpr hμ
  have e := s.embed_ae p
  rw [h] at e
  obtain ⟨w, hw⟩ := (e.symm.trans (Lp.coeFn_zero ℂ 2 μ)).exists
  exact hp _ hw

theorem embed_norm_sq (p : Wave) :
    ‖s.embed p‖ ^ 2 = ∫ w, ‖p.val (s.q w)‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (s.embed p)).symm.trans ?_
  rw [L2.inner_def]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun w => ‖p.val (s.q w)‖^2))
  apply integral_congr_ae
  filter_upwards [s.embed_ae p] with w hw
  rw [hw]
  change ⟪p.val (s.q w), p.val (s.q w)⟫_ℂ = ((‖p.val (s.q w)‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K _

theorem dominated_zero (f : ℕ → Wave) (b : Ω → ℝ) (hb : MemLp b 2 μ)
    (he : ∀ n w, ‖(f n).val (s.q w)‖ ≤ b w)
    (ht : ∀ z, Tendsto (fun n => (f n).val z) atTop (𝓝 0)) :
    Tendsto (fun n => s.embed (f n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ w, ‖(f n).val (s.q w)‖^2 ∂μ) atTop
      (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => ‖b w‖^2)
      (fun n => (s.mem (f n)).1.norm.pow 2)
      ((memLp_two_iff_integrable_sq_norm hb.1).mp hb) ?_ ?_
    · intro n
      refine Eventually.of_forall fun w => ?_
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) ((he n w).trans (le_abs_self _)) _
    · refine Eventually.of_forall fun w => ?_
      simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using (ht (s.q w)).norm.pow 2
  simp only [integral_zero, ← s.embed_norm_sq] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

theorem dominated (f : ℕ → Wave) (p : Wave) (b : Ω → ℝ) (hb : MemLp b 2 μ)
    (he : ∀ n w, ‖(f n).val (s.q w)‖ ≤ b w)
    (ht : ∀ z, Tendsto (fun n => (f n).val z) atTop (𝓝 (p.val z))) :
    Tendsto (fun n => s.embed (f n)) atTop (𝓝 (s.embed p)) := by
  have h := s.dominated_zero (fun n => f n - p) _ (hb.add (s.mem p).norm)
    (fun n w => (norm_sub_le _ _).trans (add_le_add_right (he n w) _))
    (fun z => by simpa only [Submodule.coe_sub, Pi.sub_apply, sub_self] using
      (ht z).sub_const (p.val z))
  simp only [map_sub] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp h)

#print axioms embed
#print axioms embed_ne
#print axioms embed_norm_sq
#print axioms dominated_zero
#print axioms dominated
end Sampling
end ADM.Quantum.HJ.Oscillation
