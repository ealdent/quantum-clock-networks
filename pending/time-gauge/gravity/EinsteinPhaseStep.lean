import EinsteinConeGrid

/-! # Uniform frequency increments from adjacent transverse lattice points -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open TorusSpace LatticeTT
set_option maxHeartbeats 850000

namespace Phase

/-- The two input momenta determine the frequency sum independently of
the polarization chosen by the vertex estimate. -/
def total (p q : LatticeTT.Lattice) : ℝ := freq p + freq q + freq (p+q)

private theorem radial_step {D : ℝ} {n : ℕ} (hD : 0 < D) (hn : 0 < n)
    {p p' : LatticeTT.Lattice} (h₀ : p' 0 = p 0) (h₁ : p' 1 = p 1)
    (h₂ : p' 2 = p 2 + 1) (lo : (n:ℤ) ≤ p 2) (hi : p 2 < 4 * (n:ℤ))
    (hp : (D*n)⁻¹ * freq p ∈ Set.Ioo (5/2) (11/2))
    (hp' : (D*n)⁻¹ * freq p' ∈ Set.Ioo (5/2) (11/2)) :
    freq p' - freq p ∈ Set.Icc (1/(6*D)) (2/D) := by
  have hL : 0 < D * n := by positivity
  have lower : 5*(D*n) < freq p' + freq p := by
    linarith [(lt_inv_mul_iff₀ hL).mp hp.1,(lt_inv_mul_iff₀ hL).mp hp'.1]
  have upper : freq p' + freq p < 11*(D*n) := by
    linarith [(inv_mul_lt_iff₀ hL).mp hp.2,(inv_mul_lt_iff₀ hL).mp hp'.2]
  have pos : 0 < freq p' + freq p := lt_trans (by positivity) lower
  have diff : (freq p' - freq p) * (freq p' + freq p) = 2 * (p 2:ℝ) + 1 := by
    rw [mul_comm,← sq_sub_sq,freq_sq,freq_sq]
    simp only [freqSq,Fin.sum_univ_three,h₀,h₁,h₂,Int.cast_add,Int.cast_one]
    ring
  have hlow : 2*(n:ℝ) ≤ 2 * (p 2:ℝ) + 1 := by
    exact_mod_cast (show 2*(n:ℤ) ≤ 2 * p 2 + 1 by omega)
  have hhigh : 2 * (p 2:ℝ) + 1 ≤ 8*n := by
    exact_mod_cast (show 2 * p 2 + 1 ≤ 8*(n:ℤ) by omega)
  constructor
  · apply (mul_le_mul_iff_left₀ pos).mp
    rw [diff]
    refine le_trans ?_ hlow
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  · apply (mul_le_mul_iff_left₀ pos).mp
    rw [diff]
    refine le_trans hhigh ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hD]
    linarith

/-- Increasing only the third coordinate of the first input changes both
its length and the length of the outgoing momentum in the same direction. -/
theorem step_band {D : ℝ} {n : ℕ} (hD : 0 < D) (hn : 0 < n)
    {p p' q : LatticeTT.Lattice} (h₀ : p' 0 = p 0) (h₁ : p' 1 = p 1)
    (h₂ : p' 2 = p 2 + 1) (lo : (n:ℤ) ≤ p 2) (hq : 0 ≤ q 2)
    (hi : p 2 + q 2 < 4 * (n:ℤ))
    (hp : Near (D*n)⁻¹ p q) (hp' : Near (D*n)⁻¹ p' q) :
    total p' q - total p q ∈ Set.Icc (1/(3*D)) (4/D) := by
  have a := radial_step hD hn h₀ h₁ h₂ lo (by omega)
    ⟨hp.left.1,hp.left.2.trans (by norm_num)⟩ ⟨hp'.left.1,hp'.left.2.trans (by norm_num)⟩
  have b := radial_step hD hn (p := p+q) (p' := p'+q)
    (by simp only [Pi.add_apply,h₀]) (by simp only [Pi.add_apply,h₁])
    (by simp only [Pi.add_apply,h₂]; ring) (by simp only [Pi.add_apply]; omega) hi
    ⟨lt_trans (by norm_num) hp.total.1,hp.total.2⟩
    ⟨lt_trans (by norm_num) hp'.total.1,hp'.total.2⟩
  have h : 1/(3*D) = 1/(6*D) + 1/(6*D) := by field_simp; ring
  unfold total
  constructor
  · rw [h]
    linarith only [a.1,b.1]
  · rw [show 4/D = 2/D + 2/D by ring]
    linarith only [a.2,b.2]

#print axioms step_band

end Phase
end ADM.Quantum.HJ.TensorCubic.Shell
