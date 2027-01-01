import ConeCurrent

/-! # A positive initial sector of the conserved charge

The sign of κ is kept in the normalization. Positivity follows
from the initial data and conservation, without a sign assumption
on the potential or any Cauchy uniqueness assumption.
-/
noncomputable section
namespace ADM.Cone.KG
open MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 640000

def Initial (κ : ℝ) (f : Field) : Prop :=
  ∀ x : ℝ, dt f (0,x) = (Complex.I * (κ:ℂ) - 1/2) * f (0,x)

def pairing (κ : ℝ) (f g : Field) (t : ℝ) :=
  charge f g t / (2 * Complex.I * (κ:ℂ))

variable {κ v : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

theorem density_zero (hi : Initial κ f) (hj : Initial κ g) (x : ℝ) :
    density f g (0,x) = 2 * Complex.I * (κ:ℂ) * (star (f (0,x)) * g (0,x)) := by
  rw [density, hi x, hj x]
  simp only [Complex.star_def, map_mul, map_sub, map_div₀, map_one,
    map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem pairing_eq (hk : κ ≠ 0) (hf : Solves v U f) (hg : Solves v U g)
    (hi : Initial κ f) (hj : Initial κ g) (t : ℝ) :
    pairing κ f g t = ∫ x : ℝ, star (f (0,x)) * g (0,x) := by
  have hn : 2 * Complex.I * (κ:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)
  rw [pairing, conserved hf hg t 0, charge]
  simp_rw [density_zero hi hj]
  rw [integral_const_mul, mul_div_cancel_left₀ _ hn]

theorem self_integral (a : ℝ → ℂ) :
    (∫ x : ℝ, star (a x) * a x) = ((∫ x : ℝ, ‖a x‖^2 : ℝ):ℂ) := by
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq])

theorem pairing_self (hk : κ ≠ 0) (hf : Solves v U f) (hi : Initial κ f) (t : ℝ) :
    pairing κ f f t = ((∫ x : ℝ, ‖f (0,x)‖^2 : ℝ):ℂ) := by
  rw [pairing_eq hk hf hf hi hi]
  exact self_integral (fun x => f (0,x))

theorem pairing_nonneg (hk : κ ≠ 0) (hf : Solves v U f) (hi : Initial κ f) (t : ℝ) :
    0 ≤ (pairing κ f f t).re := by
  rw [pairing_self hk hf hi, Complex.ofReal_re]
  exact integral_nonneg fun _ => sq_nonneg _

theorem trace_positive {a : ℝ → ℂ} (hc : Continuous a) (hs : HasCompactSupport a)
    (h0 : ∃ x, a x ≠ 0) : 0 < ∫ x : ℝ, ‖a x‖^2 := by
  obtain ⟨x,hx⟩ := h0
  have h : HasCompactSupport (fun y => ‖a y‖^2) :=
    HasCompactSupport.of_support_subset_isCompact hs fun y hy =>
      subset_tsupport a (show y ∈ Function.support a by
        intro he
        exact hy (by simp [he]))
  exact (hc.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero h
    (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

theorem pairing_pos (hk : κ ≠ 0) (hf : Solves v U f) (hi : Initial κ f)
    (h0 : ∃ x, f (0,x) ≠ 0) (t : ℝ) : 0 < (pairing κ f f t).re := by
  rw [pairing_self hk hf hi, Complex.ofReal_re]
  exact trace_positive (hf.smooth.continuous.comp (continuous_const.prodMk continuous_id))
    (hf.support.compact 0) h0

theorem slice_nonzero (hk : κ ≠ 0) (hf : Solves v U f) (hi : Initial κ f)
    (h0 : ∃ x, f (0,x) ≠ 0) (t : ℝ) : ∃ x, f (t,x) ≠ 0 := by
  by_contra! h
  have e : pairing κ f f t = 0 := by simp [pairing, charge, density, h]
  have hp := pairing_pos hk hf hi h0 t
  rw [e, Complex.zero_re] at hp
  exact lt_irrefl _ hp

#print axioms density_zero
#print axioms pairing_eq
#print axioms pairing_self
#print axioms pairing_nonneg
#print axioms trace_positive
#print axioms pairing_pos
#print axioms slice_nonzero
end ADM.Cone.KG
