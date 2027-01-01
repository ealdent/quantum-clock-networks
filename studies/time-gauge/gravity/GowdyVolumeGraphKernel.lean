import GowdyVolumeGraphProjection

/-! # Equality cases for the regulator
The common zero-energy sector is independent of the log-area time.
Its states have zero total momentum and are stationary in the comoving
frame. We use no lower spectral gap assumption.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {N : ℕ} [NeZero N] (A : Lattice N E)

def Quiet (x : E) := ∀ i, A.p i x = 0 ∧ diff A.q i x = 0 ∧
  A.M i x = 0 ∧ A.up i (diff A.ψ i x) = 0

theorem site_zero (b : ℝ) (i : ZMod N) (x : E) :
    siteEnergy A b i x = 0 ↔
      A.p i x = 0 ∧ diff A.q i x = 0 ∧ A.M i x = 0 ∧ A.up i (diff A.ψ i x) = 0 := by
  constructor
  · intro h
    unfold siteEnergy at h
    have aux {v w y z : E} (h : ‖v‖^2 + ‖w‖^2 + ‖y‖^2 + ‖z‖^2 = 0) :
        v = 0 ∧ w = 0 ∧ y = 0 ∧ z = 0 := by
      have h₁ := sq_nonneg ‖v‖
      have h₂ := sq_nonneg ‖w‖
      have h₃ := sq_nonneg ‖y‖
      have h₄ := sq_nonneg ‖z‖
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
    obtain ⟨hp,hq,hm,hy⟩ := aux h
    have he := (Real.exp_pos b).ne'
    have hd := (smul_eq_zero.mp hm).resolve_left he
    refine ⟨hp,(smul_eq_zero.mp hq).resolve_left he,?_,hy⟩
    rw [← A.up_down i (A.M i x),hd,map_zero]
  · rintro ⟨hp,hq,hm,hy⟩
    simp [siteEnergy,hp,hq,hm,hy]

theorem C_inner_zero (b : ℝ) (x : E) : (⟪x,C A b x⟫_ℂ).re = 0 ↔ Quiet A x := by
  have hp := (mul_pos (by positivity : 0 < 2*Real.pi) (spacing_pos N)).ne'
  rw [C_inner,mul_eq_zero,or_iff_right hp,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => siteEnergy_nonneg A b i x)]
  simp only [Finset.mem_univ,forall_const,site_zero,Quiet]

theorem P_quiet {x : E} (hx : Quiet A x) : P A x = 0 := by
  rw [P,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  simp only [fun i => (hx i).1,Finset.sum_const_zero,smul_zero]

private theorem square_zero {B : E →L[ℂ] E} {x : E} (h : B x = 0) : square B x = 0 := by
  rw [square,ContinuousLinearMap.mul_apply,h,map_zero]

theorem C_zero (b : ℝ) (x : E) : C A b x = 0 ↔ Quiet A x := by
  constructor
  · intro h
    exact (C_inner_zero A b x).mp (by rw [h,inner_zero_right,Complex.zero_re])
  intro h
  rw [C,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  suffices he : ∀ i, cell A b i x = 0 by simp only [he,Finset.sum_const_zero,smul_zero]
  intro i
  obtain ⟨hp,hq,hm,hy⟩ := h i
  have hu : (A.up i * diff A.ψ i) x = 0 := hy
  have hd : (A.down i * A.M i) x = 0 := by rw [ContinuousLinearMap.mul_apply,hm,map_zero]
  simp only [cell,staticPart,movingPart,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,square_zero hp,square_zero hq,square_zero hu,square_zero hd,
    add_zero,smul_zero]

theorem U_quiet (k a b : ℝ) {x : E} (hx : Quiet A x) : U (model A) k a b x = x := by
  have hs : (path (model A) k⁻¹).Solves 1 univ (fun _ => x) := by
    intro t _
    rw [Path.generator_apply]
    change HasDerivAt (fun _ => x) (_ • ham (model A) k t x) t
    have he : ham (model A) k t x = 0 := by
      change (P A + k⁻¹ • C A t) x = 0
      rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,P_quiet A hx,
        (C_zero A t x).mpr hx,smul_zero,add_zero]
    rw [he,smul_zero]
    exact hasDerivAt_const _ _
  exact (path (model A) k⁻¹).U_unique 1 a b hs

#print axioms Quiet
#print axioms site_zero
#print axioms C_inner_zero
#print axioms P_quiet
#print axioms C_zero
#print axioms U_quiet

end ADM.Gowdy.VolumeGraph
