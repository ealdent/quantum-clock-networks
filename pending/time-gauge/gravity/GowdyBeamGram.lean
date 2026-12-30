import GowdyBeamBase

/-! # Exact projection weight as a one-dimensional oscillatory integral -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (K K_pos K_gt)
open Real (sin cos exp)

def gap (θ : ℝ) := 1 - cos θ
def damping (k r θ : ℝ) := density 1 r * gap θ + density k r * gap (k*θ)
def twist (k r θ : ℝ) := r^2 * (sin (k*θ)/k - sin θ)
def integrand (k r θ : ℝ) := exp (-damping k r θ) * cos (twist k r θ)

theorem gram (n : ℕ) (r θ : ℝ) :
    ⟪input n r,shift θ (input n r)⟫_ℂ =
      phase (twist (K n) r θ) * (exp (-damping (K n) r θ) : ℂ) := by
  have h (i : ℕ) (hi : n+2 ≤ i) : (data n r).val i = origin := by
    simp [data,modePair,show i ≠ 0 by omega,show i ≠ n+1 by omega]
  rw [input,shift,rotate_gen,gen,gen,
    inner_ket _ _ (N:=n+2) (fun i hi => ?_) (fun i hi => ?_)]
  · rw [Finset.prod_range_succ,Finset.prod_range_succ']
    have he : ∀ i ∈ Finset.range n,
        ⟪(pack (data n r)).val (i+1),(pack (Operator.turn (angles θ) (data n r))).val (i+1)⟫_ℂ = 1 := by
      intro i hi
      have hs : (data n r).val (i+1) = origin := by
        have h' := Finset.mem_range.mp hi
        simp [data,modePair,show i ≠ n by omega]
      simp only [pack,Operator.turn,hs,rot_origin,inner_self_eq_norm_sq_to_K,coherent_norm]
      norm_num
    rw [Finset.prod_eq_one he,one_mul]
    simp only [pack,Operator.turn,low_data,high_data,angles,low_freq,high_freq,one_mul]
    rw [orbit_gram zero_lt_one (by norm_num : (1:ℝ)^2 = 1),
      orbit_gram (K_pos n) (by norm_num : (-1:ℝ)^2 = 1),mul_mul_mul_comm,
      ←phase_add,←Complex.ofReal_mul,←Real.exp_add]
    unfold twist damping gap
    ring_nf
  · simp only [pack,h i hi,coherent_origin]; rfl
  · simp only [pack,Operator.turn,h i hi,rot_origin,coherent_origin]; rfl

theorem gram_re (n : ℕ) (r θ : ℝ) :
    (⟪input n r,shift θ (input n r)⟫_ℂ).re = integrand (K n) r θ := by
  rw [gram,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  simp [integrand,phase,Complex.exp_re,mul_comm]

def circumference : ℝ := 2*Real.pi

theorem circumference_pos : 0 < circumference := by unfold circumference; positivity

theorem projection_sq (x : Sector) :
    ‖avgMap x‖^2 = circumference * (⟪x,average x⟫_ℂ).re := by
  have h : ⟪avgMap x,avgMap x⟫_ℂ = (circumference:ℂ) * ⟪average x,x⟫_ℂ :=
    inner_projected (avgMap x) x
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),h,←inner_conj_symm x (average x)]
  change ((circumference:ℂ) * ⟪average x,x⟫_ℂ).re = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,zero_mul,sub_zero]

theorem weight_sq (n : ℕ) (r : ℝ) :
    weight n r ^ 2 = circumference * ∫ θ in (0:ℝ)..circumference, integrand (K n) r θ := by
  rw [weight,projection,projection_sq]
  let L := Complex.reCLM.comp ((innerSL ℂ (input n r)).restrictScalars ℝ)
  change circumference * L (∫ θ in (0:ℝ)..circumference, shift θ (input n r)) = _
  rw [← L.intervalIntegral_comp_comm ((shift_continuous _).intervalIntegrable _ _)]
  exact congrArg (circumference*·) (intervalIntegral.integral_congr
    (f:=fun θ => L (shift θ (input n r))) (fun θ _ => gram_re n r θ))

#print axioms gram
#print axioms weight_sq

end ADM.Gowdy.Beam
