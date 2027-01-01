import RetardedPositive
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Two tests exclude a positive configuration law

At a single nonzero half-lapse, only the real parts of two integrated
residuals have to vanish. No symmetry of a Hilbert-space operator,
spatial equation, volume moment or topology of configurations is used.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open MeasureTheory Filter
open scoped ComplexConjugate

def residual (u : Interaction) (Λ : ℝ) (s : R) (e : ℂ) (p : Wave) : Wave :=
  Half.halfH u Λ s p - e • p

def center (u : Interaction) (Λ : ℝ) (s : R) (e : ℂ) : Wave :=
  Half.halfH u Λ s seed - conj e • seed

def potential (u : Interaction) (Λ : ℝ) (s : R) (z : Q) : ℂ :=
  (region.calculus.value z (Half.halfU u Λ s) : ℂ)

theorem residual_value (u : Interaction) (Λ : ℝ) (s : R) (e : ℂ) (p : Wave) (z : Q) :
    (residual u Λ s e p).val z =
      (Half.halfK s p).val z + (potential u Λ s z - e) * p.val z := by
  rw [residual,Half.halfH_base,LinearMap.add_apply,Submodule.coe_sub,Pi.sub_apply,
    Submodule.coe_add,Pi.add_apply,mult_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,sub_mul,add_sub_assoc]
  rfl

theorem center_residual (u : Interaction) (Λ : ℝ) (s : R) (e : ℂ) (z : Q) :
    ((residual u Λ s e (center u Λ s e)).val z).re = ‖potential u Λ s z - e‖ ^ 2 := by
  have hc : (center u Λ s e).val z = conj (potential u Λ s z - e) := by
    rw [center,Half.halfH_seed,Submodule.coe_sub,Pi.sub_apply,atom_apply,
      Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,seed_apply,mul_one,
      potential,map_sub,Complex.conj_ofReal]
  have hk : Half.halfK s (center u Λ s e) = 0 := by
    rw [center,Half.halfH_seed,map_sub,map_smul,Half.halfK_atom,Half.halfK_seed,
      smul_zero,sub_zero]
  rw [residual_value,hk,hc,Submodule.coe_zero,Pi.zero_apply,zero_add,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

variable {Ω : Type*} [MeasurableSpace Ω]

def MeanZero (μ : Measure Ω) (σ : Ω → Q) (p : Wave) : Prop :=
  Integrable (fun x => (p.val (σ x)).re) μ ∧
  (∫ x, (p.val (σ x)).re ∂μ) = 0

theorem potential_ae {μ : Measure Ω} {σ : Ω → Q} {u : Interaction} {Λ : ℝ} {s : R} {e : ℂ}
    (h : MeanZero μ σ (residual u Λ s e (center u Λ s e))) :
    ∀ᵐ x ∂μ, potential u Λ s (σ x) = e := by
  have n (x : Ω) : 0 ≤ ((residual u Λ s e (center u Λ s e)).val (σ x)).re := by
    rw [center_residual]
    exact sq_nonneg _
  have hz := (integral_eq_zero_iff_of_nonneg n h.1).mp h.2
  filter_upwards [hz] with x hx
  change ((residual u Λ s e (center u Λ s e)).val (σ x)).re = 0 at hx
  rw [center_residual,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at hx
  exact hx

theorem no_pair {s a : R} (ha : ∀ z, 0 < region.calculus.value z (detector s a))
    (u : Interaction) (Λ : ℝ) (e : ℂ) (μ : Measure Ω) [NeZero μ] (σ : Ω → Q)
    (h : MeanZero μ σ (residual u Λ s e (center u Λ s e)))
    (k : MeanZero μ σ (residual u Λ s e (trial u Λ s a))) : False := by
  let Y (x : Ω) := region.calculus.value (σ x) (detector s a)
  have he : (fun x => -((residual u Λ s e (trial u Λ s a)).val (σ x)).re) =ᵐ[μ] Y := by
    filter_upwards [potential_ae h] with x hx
    rw [residual_value,hx,sub_self,zero_mul,add_zero,kinetic_trial,Submodule.coe_neg,Pi.neg_apply,
      atom_apply,Complex.neg_re,Complex.ofReal_re,neg_neg]
  have hi : Integrable Y μ := k.1.neg.congr he
  have hz : (∫ x, Y x ∂μ) = 0 := by
    rw [← integral_congr_ae he,integral_neg,k.2,neg_zero]
  obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg (fun x => (ha (σ x)).le) hi).mp hz).exists
  exact (ha (σ x)).ne' hx

/-- The second probe is selected by the lapse independently of
the potential, eigenvalue and sampling law. -/
theorem two_tests {s : R} (hs : s ≠ 0) :
    ∃ a, (a = sn 0 ∨ a = cs 0) ∧
      ∀ (u : Interaction) (Λ : ℝ) (e : ℂ) (μ : Measure Ω) [NeZero μ] (σ : Ω → Q),
      MeanZero μ σ (residual u Λ s e (center u Λ s e)) →
      MeanZero μ σ (residual u Λ s e (trial u Λ s a)) → False := by
  obtain ⟨a,pa,ha⟩ := trig_detector hs
  exact ⟨a,pa,fun u Λ e μ _ σ => no_pair ha u Λ e μ σ⟩

#print axioms center_residual
#print axioms potential_ae
#print axioms no_pair
#print axioms two_tests
end ADM.Quantum.Retarded
