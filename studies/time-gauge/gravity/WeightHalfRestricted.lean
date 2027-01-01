import WeightHalfSymbol
import WeightEigen

/-! # A single nonzero lapse obstructs positive eigenfunctionals

The test algebra need only contain one product of two half-density
integrals whose smearings have nonzero overlap with the lapse.
-/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 870000

variable {G : L → Prop} {u : Interaction} {Λ : ℝ} {N : R} {c : ℂ}
  {ℓ : ↥(domain G) →ₗ[ℂ] ℂ}

namespace Solves

theorem zero_of_constant (h : Solves ℓ u Λ N c) (hs : SquarePositive ℓ)
    (p : domain G) {d : ℂ} (hd : d ≠ 0) (hk : gravK N p.val = d • seed) : ℓ = 0 := by
  obtain ⟨hp,he⟩ := h.kinetic hs p
  have e : (⟨gravK N p.val,hp⟩ : domain G) = d • OrderTest.unit G := Subtype.ext hk
  rw [e, map_smul, smul_eq_mul] at he
  exact hs.unit_zero ((mul_eq_zero.mp he).resolve_left hd)

theorem zero_of_half_product (h : Solves ℓ u Λ N c) (hs : SquarePositive ℓ)
    {f g₁ : R} (hfg : avg (N*f*g₁) ≠ 0)
    (hp : mult (smearedHalf f) (atom (smearedHalf g₁)) ∈ domain G) : ℓ = 0 := by
  have hd : (3/16:ℂ) * (avg (N*f*g₁):ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hfg)
  exact h.zero_of_constant hs ⟨_,hp⟩ hd (smearedHalf_kinetic N f g₁)

theorem zero_of_half_mem (h : Solves ℓ u Λ N c) (hs : SquarePositive ℓ)
    (hN : N ≠ 0) (hp : mult halfDensity (atom (region.constant N * halfDensity)) ∈ domain G) :
    ℓ = 0 := by
  have hd : (3/16:ℂ) * (avg (N^2):ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (lapse_square_pos hN).ne')
  exact h.zero_of_constant hs ⟨_,hp⟩ hd (half_kinetic N)

theorem zero_of_half (h : Solves ℓ u Λ N c) (hs : SquarePositive ℓ)
    (hN : N ≠ 0) (ha : G halfDensity) (hb : G (region.constant N * halfDensity)) : ℓ = 0 :=
  h.zero_of_half_mem hs hN (mult_mem ha (atom_mem hb))

end Solves

#print axioms Solves.zero_of_constant
#print axioms Solves.zero_of_half_product
#print axioms Solves.zero_of_half_mem
#print axioms Solves.zero_of_half
end ADM.Quantum.Weight
