import GowdyVolumeSharpPacket

/-! # Radiation Gram kernel before restoring the linear drift -/
noncomputable section
namespace ADM.Gowdy.VolumeGram
open History Filter MeasureTheory Set VolumeProp VolumeGraph VolumeSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E) (v : fixed A)
variable {s h t u k l D : ℝ}

def wave (t k : ℝ) : fixed A := U (physical A) k 0 t v

def K (t k l : ℝ) : ℂ := ⟪wave A v t k,wave A v t l⟫_ℂ

theorem wave_norm (t k : ℝ) : ‖wave A v t k‖ = ‖v‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem diagonal (hn : ‖v‖ = 1) (t k : ℝ) : K A v t k k = 1 := by
  rw [K,inner_self_eq_norm_sq_to_K,wave_norm,hn]
  simp

theorem initial (hn : ‖v‖ = 1) (k l : ℝ) : K A v 0 k l = 1 := by
  simp only [K,wave,VolumeProp.self,inner_self_eq_norm_sq_to_K,hn]
  simp

theorem bounded (hn : ‖v‖ = 1) (t k l : ℝ) : ‖K A v t k l‖ ≤ 1 := by
  rw [K]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [wave_norm,wave_norm,hn,mul_one]

theorem hermitian (t k l : ℝ) : conj (K A v t k l) = K A v t l k :=
  inner_conj_symm _ _

omit [CompleteSpace E] in
theorem gram_sum {ι : Type*} (F : Finset ι) (y : ι → E) (w : ι → ℂ) :
    (∑ i ∈ F, ∑ j ∈ F, conj (w i) * w j * ⟪y i,y j⟫_ℂ) =
      ((‖∑ i ∈ F, w i • y i‖^2 : ℝ) : ℂ) := by
  let z := ∑ i ∈ F, w i • y i
  refine Eq.trans (b := ⟪z,z⟫_ℂ) ?_ ?_
  · unfold z
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    simp only [inner_smul_left,inner_smul_right,mul_assoc,mul_left_comm]
  · rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _

theorem gram {ι : Type*} (t : ℝ) (F : Finset ι) (p : ι → ℝ) (w : ι → ℂ) :
    (∑ i ∈ F, ∑ j ∈ F, conj (w i) * w j * K A v t (p i) (p j)) =
      ((‖∑ i ∈ F, w i • wave A v t (p i)‖^2 : ℝ) : ℂ) := by
  exact gram_sum F (fun i => wave A v t (p i)) w

theorem positive {ι : Type*} (t : ℝ) (F : Finset ι) (p : ι → ℝ) (w : ι → ℂ) :
    0 ≤ (∑ i ∈ F, ∑ j ∈ F, conj (w i) * w j * K A v t (p i) (p j)).re := by
  rw [gram,Complex.ofReal_re]
  exact sq_nonneg _

private theorem pair_rate (B : Model E) (t k l : ℝ) (x y : E) :
    ⟪x,(-Complex.I) • ham B l t y⟫_ℂ + ⟪(-Complex.I) • ham B k t x,y⟫_ℂ =
      Complex.I * (((k⁻¹-l⁻¹ : ℝ) : ℂ)) * ⟪x,B.C t y⟫_ℂ := by
  have hp : ⟪B.P t x,y⟫_ℂ = ⟪x,B.P t y⟫_ℂ := (B.P_sa t).isSymmetric _ _
  have hc : ⟪B.C t x,y⟫_ℂ = ⟪x,B.C t y⟫_ℂ := (B.C_sa t).isSymmetric _ _
  rw [inner_smul_left,inner_smul_right,ham,ham,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ← Complex.coe_smul,← Complex.coe_smul,inner_add_right,inner_add_left,inner_smul_left,
    inner_smul_right,hp,hc,Complex.conj_ofReal,map_neg,Complex.conj_I,Complex.ofReal_sub]
  ring

theorem derivative (t k l : ℝ) :
    HasDerivAt (fun r => K A v r k l)
      (Complex.I * (((k⁻¹-l⁻¹ : ℝ) : ℂ)) *
        ⟪wave A v t k,(physical A).C t (wave A v t l)⟫_ℂ) t := by
  have hd := (VolumeProp.derivative (physical A) k 0 t v).inner ℂ
    (VolumeProp.derivative (physical A) l 0 t v)
  rw [pair_rate] at hd
  exact hd


#print axioms wave
#print axioms K
#print axioms wave_norm
#print axioms diagonal
#print axioms initial
#print axioms bounded
#print axioms hermitian
#print axioms gram_sum
#print axioms gram
#print axioms positive
#print axioms derivative
end ADM.Gowdy.VolumeGram
