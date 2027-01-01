import SliceReductionScan

/-! # A separation radius with an explicit power of Planck's constant -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
variable {G : ℝ → X → Op E} {c D k M N r t d : ℝ}
  {A : X → Op F} {B : Op F} {x y : X}

/-- The volume of the excluded set can be a fixed multiple of h²
even when the only derivative bound is of order 1/h. -/
theorem radius {h : ℝ} (hc : 0 < c) (hm : 0 ≤ M) (hn : 0 < N)
    (hh : 0 < h) (hu : h ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/(4*π) ∧ (4*π*d)^3 = c/(8*M*N+c)*h^2 ∧
      c*h/2 + 2*M*(N/h)*(4*π*d)^3 ≤ 3*(c*h)/4 := by
  let W := 8*M*N+c
  have hw : 0 < W := by unfold W; positivity
  have hw' : c ≤ W := le_add_of_nonneg_left (by positivity)
  let z := c/W*h^2
  have hz : 0 < z := by unfold z; positivity
  have hb : z ≤ 1 :=
    mul_le_one₀ ((div_le_one hw).mpr hw') (by positivity)
      (pow_le_one₀ hh.le hu)
  let a := z ^ ((1:ℝ)/3)
  have ha : 0 < a := Real.rpow_pos_of_pos hz _
  have h₃ : a^3 = z := by
    simpa only [a,Nat.cast_ofNat,one_div] using
      Real.rpow_inv_natCast_pow hz.le (by decide : (3:ℕ) ≠ 0)
  have ha' : a ≤ 1 := (pow_le_pow_iff_left₀ ha.le zero_le_one (by decide : (3:ℕ) ≠ 0)).mp
    (by rw [h₃,one_pow]; exact hb)
  have hd : 4*π*(a/(4*π)) = a := by field_simp
  refine ⟨a/(4*π),by positivity,div_le_div_of_nonneg_right ha' (by positivity),?_,?_⟩
  · rw [hd,h₃]
  rw [hd,h₃]
  unfold z
  have hle : 8*M*N ≤ W := le_add_of_nonneg_right hc.le
  field_simp
  linarith only [hle]
#print axioms radius

end Reduction

end ADM.Slice
