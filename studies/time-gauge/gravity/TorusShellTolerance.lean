import TorusShellSpare

/-! # Deterministic calibration of circular and standing-mode errors -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


def aperture : AllMode → ℝ
  | .inl _ => 1 / (Real.sqrt 2 * max ρ.val ρ.val⁻¹)
  | .inr (i,_) => LatticeAtlas.envelope (idx i 0) / (2 * gain b i)

theorem aperture_pos (j : AllMode) : 0 < aperture b ρ j := by
  rcases j with g|⟨i,d⟩
  · exact div_pos zero_lt_one (mul_pos (by positivity) (lt_max_of_lt_left ρ.property))
  exact div_pos (LatticeAtlas.envelope_pos _) (mul_pos zero_lt_two (gain_pos b i))

theorem shear_error {R : ℝ} {z y : Labels} {g : Fin 5}
    (hg : ‖z (.inl g) - y (.inl g)‖ ≤ R * aperture b ρ (.inl g)) :
    ((rawQ b ρ 1 z).1 g - (rawQ b ρ 1 y).1 g)^2 ≤ R^2 ∧
    ((rawP b ρ 1 z).1 g - (rawP b ρ 1 y).1 g)^2 ≤ R^2 := by
  have hρ := ρ.property
  have ht : 0 < Real.sqrt 2 := by positivity
  have hm : 0 < Real.sqrt 2 * max ρ.val ρ.val⁻¹ := mul_pos ht (lt_max_of_lt_left hρ)
  rw [aperture,mul_one_div,le_div_iff₀' hm] at hg
  have hq := (mul_le_mul
    (mul_le_mul_of_nonneg_left (le_max_right ρ.val ρ.val⁻¹) ht.le)
    (Complex.abs_re_le_norm (z (.inl g) - y (.inl g))) (abs_nonneg _) hm.le).trans hg
  have hp := (mul_le_mul
    (mul_le_mul_of_nonneg_left (le_max_left ρ.val ρ.val⁻¹) ht.le)
    (Complex.abs_im_le_norm (z (.inl g) - y (.inl g))) (abs_nonneg _) hm.le).trans hg
  simp only [Complex.sub_re,Complex.sub_im] at hq hp
  simp only [rawQ,rawP,← mul_sub,mul_one,div_eq_mul_inv]
  constructor
  · rw [← sq_abs,abs_mul,abs_of_pos (show 0 < Real.sqrt 2 * ρ.val⁻¹ by positivity)]
    exact pow_le_pow_left₀ (by positivity) hq 2
  rw [← sq_abs,abs_mul,abs_of_pos (show 0 < Real.sqrt 2 * ρ.val by positivity)]
  exact pow_le_pow_left₀ (by positivity) hp 2

theorem standing_error {R : ℝ} {z y : Labels} {i : Site}
    (hi : ∀ d, ‖z (.inr (i,d)) - y (.inr (i,d))‖ ≤ R * aperture b ρ (.inr (i,d))) :
    sqLength ((rawQ b ρ 1 z).2 i - (rawQ b ρ 1 y).2 i) ≤ R^2 ∧
    sqLength ((rawP b ρ 1 z).2 i - (rawP b ρ 1 y).2 i) ≤ R^2 := by
  let u := z (.inr (i,true)) - y (.inr (i,true))
  let v := conj (z (.inr (i,false)) - y (.inr (i,false)))
  let e := LatticeAtlas.envelope (idx i 0)
  have he : 0 < e := LatticeAtlas.envelope_pos _
  have hw := b.pos i
  have hg := gain_pos b i
  have hl : gain b i / e * (‖u‖ + ‖v‖) ≤ R := by
    have h1 : ‖u‖ ≤ R * (e / (2 * gain b i)) := hi true
    have h2 : ‖v‖ ≤ R * (e / (2 * gain b i)) := by unfold v; rw [Complex.norm_conj]; exact hi false
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (div_pos hg he).le).trans_eq ?_
    field_simp
    ring

  have hq : sqLength ((rawQ b ρ 1 z).2 i - (rawQ b ρ 1 y).2 i) =
      ((b.width i)⁻¹ / e * ‖u+v‖)^2 := by
    rw [mul_pow,Complex.sq_norm]
    simp [rawQ,sumLabel,diffLabel,sqLength,u,v,e,Complex.normSq_apply,div_eq_mul_inv]
    ring
  have hp : sqLength ((rawP b ρ 1 z).2 i - (rawP b ρ 1 y).2 i) =
      (b.width i / e * ‖u-v‖)^2 := by
    rw [mul_pow,Complex.sq_norm]
    simp [rawP,sumLabel,diffLabel,sqLength,u,v,e,Complex.normSq_apply,div_eq_mul_inv]
    ring
  rw [hq,hp]
  constructor
  · exact pow_le_pow_left₀ (by positivity) ((mul_le_mul
      (div_le_div_of_nonneg_right (le_max_right _ _) he.le)
      (norm_add_le u v) (norm_nonneg _) (div_pos hg he).le).trans hl) 2
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul
    (div_le_div_of_nonneg_right (le_max_left _ _) he.le)
    (norm_sub_le u v) (norm_nonneg _) (div_pos hg he).le).trans hl) 2

#print axioms shear_error
#print axioms standing_error

end ADM.Quantum.AntiWick.Infinite.Shell
