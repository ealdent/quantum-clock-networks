import GowdyBeamShell

/-! # Actual local rotations of the evolved state in the common spectral basis -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
variable {B : Prescription} {k d r : ℝ} {i n : ℕ}

theorem site_gram (i : ℕ) (δ : ℝ) (w : Modes) :
    ⟪gen w,rotate (Charges.angle i δ) (gen w)⟫_ℂ =
      ⟪coherent (w.val i),coherent (Label.rot δ (w.val i))⟫_ℂ := by
  have h : pack (Operator.turn (Charges.angle i δ) w) =
      fill (pack w) i (coherent (Label.rot δ (w.val i))) := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst j
      simp [pack,Operator.turn,Charges.angle,fill]
    simp [pack,Operator.turn,Charges.angle,fill,hj,Label.rot]
  have hu := inner_fill_right (pack w) (pack w) i ((pack w).val i)
  rw [fill_self] at hu
  change ⟪gen w,gen w⟫_ℂ = _ * ⟪coherent (w.val i),coherent (w.val i)⟫_ℂ at hu
  rw [gen_inner,inner_self_eq_norm_sq_to_K (coherent (w.val i)),coherent_norm] at hu
  norm_num at hu
  rw [rotate_gen,gen,gen,h,inner_fill_right,← hu,one_mul]
  rfl

def jump (n : ℕ) (r : ℝ) (t : Time) (i : ℕ) (q δ : ℝ) :=
  evolve Fock.origin t (avgMap (phase (q * Real.sin δ) • input n r -
    rotate (Charges.angle i δ) (input n r)))

theorem jump_norm (hk : 0 < k) (hd : d^2 = 1)
    (hi : (data n r).val i = launch k d r) (t : Time) (δ : ℝ) :
    ‖jump n r t i (-d*r^2/k) δ‖^2 ≤ ‖avgMap‖^2 * density k r * δ^2 := by
  have hc : 0 ≤ density k r := by unfold density; positivity
  have hg : ⟪input n r,rotate (Charges.angle i δ) (input n r)⟫_ℂ =
      phase (-d*r^2/k*Real.sin δ) * (Real.exp (-(density k r*gap δ)):ℂ) := by
    rw [input,site_gram,hi,orbit_gram hk hd]
    rfl
  have hn : ‖input n r‖ = 1 := gen_norm _
  rw [jump,LinearIsometryEquiv.norm_map,mul_assoc]
  apply (pow_le_pow_left₀ (norm_nonneg _) (avgMap.le_opNorm _) 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,phase_norm,LinearIsometryEquiv.norm_map,hn,
    inner_smul_left,hg,←mul_assoc,Complex.conj_mul',phase_norm]
  simp [Complex.exp_re]
  linarith [Real.add_one_le_exp (-(density k r * gap δ)),
    mul_le_mul_of_nonneg_left (gap_bound δ) hc]

theorem avg_turn (θ : ℕ → ℝ) (x : Sector) :
    (avgMap (rotate θ x)).val = rotate θ (avgMap x).val := by
  exact (commute_average _ (fun p y => by rw [← rotate_add,← rotate_add,add_comm]) x).symm

theorem jump_value (n : ℕ) (r : ℝ) (t : Time) (i : ℕ) (q δ : ℝ) :
    (jump n r t i q δ).val = (weight n r:ℂ) •
      (phase (q*Real.sin δ) • (flying n r t).val - rotate (Charges.angle i δ) (flying n r t).val) := by
  rw [jump,evolve_val,map_sub,map_smul,Submodule.coe_sub,Submodule.coe_smul_of_tower,avg_turn]
  change evolution Fock.origin t (phase (q*Real.sin δ) • (projection n r).val -
    rotate _ (projection n r).val) = _
  rw [← prepared_eq,Submodule.coe_smul_of_tower,map_sub,map_smul,map_smul,map_smul,
    map_smul,← evolution_rotate,smul_sub,smul_comm (weight n r:ℂ)]
  rfl

theorem rotated_inner {x : fixed} (y : Sector) {q : ℝ} (hq : Charges.Has i q x) (δ : ℝ) :
    ⟪x.val, rotate (Charges.angle i δ) y⟫_ℂ = phase (q*δ) * ⟪x.val,y⟫_ℂ := by
  have he := (rotate (Charges.angle i δ)).inner_map_map x.val y
  rw [hq δ,inner_smul_left] at he
  rw [← he,← mul_assoc,Complex.mul_conj',phase_norm]
  norm_num

theorem jump_coeff (H : Strict B) (n : ℕ) (r : ℝ) (t : Time) (i : ℕ) (q δ : ℝ)
    (z : Balanced) :
    ⟪H.eigenbasis z,jump n r t i q δ⟫_ℂ =
      (weight n r:ℂ) * ((phase (q*Real.sin δ) - phase (Circular.charge (z.val i)*δ)) *
        ⟪H.eigenbasis z,flying n r t⟫_ℂ) := by
  change ⟪(H.eigenbasis z).val,(jump n r t i q δ).val⟫_ℂ = _
  rw [jump_value,inner_smul_right,inner_sub_right,inner_smul_right,
    rotated_inner _ (Charges.basis_charge H z i),sub_mul]
  rfl

#print axioms jump_norm
#print axioms jump_coeff

end ADM.Gowdy.Beam
