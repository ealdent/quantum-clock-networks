import SliceShift
import SlicePairBase

/-! # Separation by powers of a shifted multiplication meter -/
noncomputable section
namespace ADM.Slice.Shift
open Pair Set Filter MeasureTheory
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 950000

variable {f : ℝ → ℝ} {hf : Continuous f} {hb : ∃ C : ℝ, ∀ r, |f r| ≤ C}
    {A : Op H} {a b c : ℝ} {ξ ζ : H}

/-- Shift the spectrum to the nonnegative real axis, reversing the order
so that high readings lie in the slower growing band. -/
def reverseMeter (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C)
    (c : ℝ) : Op H := (c:ℂ) • 1 - meter f hf hb

theorem reverse_commute (hc : Commute A (meter f hf hb)) (c : ℝ) :
    Commute A (reverseMeter f hf hb c) :=
  ((Commute.one_right A).smul_right (c:ℂ)).sub_right hc

theorem reverse_power (hf : Continuous f) (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C)
    (h : ∀ x, f x ≤ c) (n : ℕ) (ζ : H) :
    ∀ᵐ x ∂volume, ‖((reverseMeter f hf hb c ^ n) ζ) x‖ = (c - f x)^n * ‖ζ x‖ := by
  induction n with
  | zero => simp only [pow_zero,ContinuousLinearMap.one_apply,one_mul,eventually_true]
  | succ n ih =>
    let ψ := (reverseMeter f hf hb c ^ n) ζ
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    change ∀ᵐ x ∂volume, ‖((c:ℂ) • ψ - meter f hf hb ψ) x‖ = _
    filter_upwards [Lp.coeFn_sub ((c:ℂ) • ψ) (meter f hf hb ψ),Lp.coeFn_smul (c:ℂ) ψ,
      meter_ae f hf hb ψ,ih] with x h₁ h₂ h₃ h₄
    change ‖ψ x‖ = _ at h₄
    rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,← sub_mul,← Complex.ofReal_sub,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (h x)),
      h₄,pow_succ',mul_assoc]

theorem high_power_bound (hf : Continuous f) (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C)
    (h : ∀ x, f x ≤ c) (hζ : ∀ᵐ y ∂volume, ζ y ≠ 0 → b ≤ f y) (n : ℕ) :
    ‖(reverseMeter f hf hb c ^ n) ζ‖ ≤ (c-b)^n * ‖ζ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [reverse_power hf hb h n ζ,hζ] with x hx hk
  rw [hx]
  by_cases he : ζ x = 0
  · rw [he,norm_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (h x))
    (sub_le_sub_left (hk he) c) n) (norm_nonneg _)

/-- Any vector obtained by restricting ψ to readings ≤ a is controlled
by the high powers of the full vector. -/
theorem low_power_bound (hf : Continuous f) (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C)
    (h : ∀ x, f x ≤ c) (ha : a ≤ c)
    (he : ⇑ξ =ᵐ[volume] {x | f x ≤ a}.indicator (⇑ζ)) (n : ℕ) :
    (c-a)^n * ‖ξ‖ ≤ ‖(reverseMeter f hf hb c ^ n) ζ‖ := by
  have hn := pow_nonneg (sub_nonneg.mpr ha) n
  rw [← abs_of_nonneg hn,← Real.norm_eq_abs,← Complex.norm_real,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [reverse_power hf hb h n ζ,he,Lp.coeFn_smul (((c-a)^n:ℝ):ℂ) ξ]
    with x hx hξ hm
  rw [hm,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,hξ]
  by_cases he : x ∈ {x | f x ≤ a}
  · rw [indicator_of_mem he,hx]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr ha)
      (sub_le_sub_left he c) n) (norm_nonneg _)
  rw [indicator_of_notMem he,norm_zero,mul_zero]
  exact norm_nonneg _

#print axioms reverse_commute
#print axioms reverse_power
#print axioms high_power_bound
#print axioms low_power_bound
end ADM.Slice.Shift
