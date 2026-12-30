import ShiftUniform
import ShiftModes

/-! # Finite-generator bounds for all spatial directions force a zero density reading -/
noncomputable section
namespace ADM.Quantum.ShiftBound
open TorusSpace Wheeler HJ Filter Half Weight
open Shear (Frequencies gain)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

/-- The expectation of a positive density times a prescribed profile. -/
def Positive (F : R →ₗ[ℝ] ℝ) := ∀ f, (∀ x, 0 ≤ eval x f) → 0 ≤ F f

variable {F : R →ₗ[ℝ] ℝ} {r : ℝ}

theorem Positive.estimate (p : Positive F) {f : R} {M : ℝ}
    (h : ∀ x, |eval x f| ≤ M) : |F f| ≤ F 1 * M := by
  have e := p (M • (1:R) + f) (fun x => by
    rw [map_add,map_smul,smul_eq_mul,map_one,mul_one]
    linarith [(abs_le.mp (h x)).1])
  have d := p (M • (1:R) - f) (fun x => by
    rw [map_sub,map_smul,smul_eq_mul,map_one,mul_one]
    exact sub_nonneg.mpr (abs_le.mp (h x)).2)
  rw [map_add,map_smul,smul_eq_mul] at e
  rw [map_sub,map_smul,smul_eq_mul] at d
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def response (F : R →ₗ[ℝ] ℝ) (r : ℝ) (f : ℕ → R) (n : ℕ) : R →ₗ[ℝ] ℝ :=
  F.comp (test r (f n))

theorem regular_response (p : Positive F) (r : ℝ) {f : ℕ → R}
    (hb : ∀ n, UnitBound (f n))
    (hd : ∀ n x, |eval x (chart.d 0 (f n))| ≤ (n:ℝ)) : Uniform (response F r f) := by
  intro n
  refine ⟨F 1 * ((n:ℝ)+|1+r|),fun h M hM h0 h1 => ?_⟩
  rw [response,LinearMap.comp_apply,mul_assoc]
  apply p.estimate
  intro x
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_neg,map_smul,smul_eq_mul,map_mul]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_neg,abs_mul,abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul (hd n x) (h0 x) (abs_nonneg _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (hb n x)).trans (h1 x))
      (abs_nonneg _))

theorem matched {K : Frequencies} (p : Positive F)
    (s : Along K (response F r mode)) (c : Along K (response F r partner)) :
    ∃ C : ℝ, ∀ j, |(K.seq j:ℝ) * r * F 1| ≤ C := by
  obtain ⟨C,hC⟩ := bounded (regular_response p r mode_bound mode_deriv) s (fun _ => 0)
    (fun n => -partner n) (by intro j x; rw [map_neg,partner_eval,add_zero])
  obtain ⟨D,hD⟩ := bounded (regular_response p r partner_bound partner_deriv) c
    (fun j => Real.pi / 2 / (K.seq j:ℝ)) mode (by
      intro j x
      have hn : (K.seq j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (K.pos j).ne'
      rw [mode_eval,mul_add,mul_div_cancel₀ _ hn,Real.cos_add_pi_div_two,neg_neg])
  refine ⟨C+D,fun j => ?_⟩
  have h := hC j
  rw [map_neg,abs_neg] at h
  rw [← smul_eq_mul,← map_smul,← rates]
  rw [map_sub]
  exact (abs_sub _ _).trans (add_le_add h (hD j))

theorem zero {K : Frequencies} (p : Positive F) (hr : r ≠ 0)
    (s : Along K (response F r mode)) (c : Along K (response F r partner)) :
    F 1 = 0 := by
  obtain ⟨C,h⟩ := matched p s c
  by_contra he
  have hp : 0 < |r * F 1| := abs_pos.mpr (mul_ne_zero hr he)
  obtain ⟨j,hj⟩ := exists_nat_gt (C / |r * F 1|)
  have e := (div_lt_iff₀ hp).mp (hj.trans_le
    (by exact_mod_cast K.incr.id_le j : (j:ℝ) ≤ (K.seq j:ℝ)))
  have h' := h j
  rw [mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h'
  exact e.not_ge h'

#print axioms Positive.estimate
#print axioms regular_response
#print axioms matched
#print axioms zero
end ADM.Quantum.ShiftBound
