import TorusMovingBase
import TorusMotionSlots
import TorusMotionFlowJet

/-! # The cost of one stored canonical coordinate in the moving comparison -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open LatticeCharge (Site idx)
open TorusAtlas (wave frame modeUnit mode_index tone_coeff norm_wave shearUnit)
open LatticeAtlas (atomTT coefficient envelope envelope_pos)
open TensorForm (Index K K_ge_one)
open TorusModuli (basis basis_pair)
open TorusAtlas.Project (frame_wave frame_shear)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- One unit in the chart's bounded sequence, before applying the atlas envelope. -/
def storedQ (i : Site) (k : Fin 2) : Input := (0,envelope (idx i k) • wave i k,0)
def storedP (i : Site) (k : Fin 2) : Input := (0,0,envelope (idx i k) • wave i k)

private theorem stored_norm (i : Site) (k : Fin 2) :
    ‖envelope (idx i k) • wave i k‖ ≤ 1 := by
  have he := envelope_pos (idx i k)
  rw [norm_smul,Real.norm_of_nonneg he.le]
  exact (mul_le_mul_of_nonneg_left (norm_wave i k) he.le).trans_eq (mul_inv_cancel₀ he.ne')

theorem storedQ_norm (i : Site) (k : Fin 2) : ‖storedQ i k‖ ≤ 1 := by
  rw [storedQ,Prod.norm_def]
  exact max_le (by simp) (by rw [Prod.norm_def]; exact max_le (stored_norm i k) (by simp))

theorem storedP_norm (i : Site) (k : Fin 2) : ‖storedP i k‖ ≤ 1 := by
  rw [storedP,Prod.norm_def]
  exact max_le (by simp) (by rw [Prod.norm_def]; exact max_le (by simp) (stored_norm i k))

/-- Parseval evaluated on a single TT standing wave, with both Hessian indices. -/
theorem slot_J (i : Index) : J (atomTT i) = K i ^ 2 := by
  have h := (Osgood.modalCurve_hasSum (modeUnit i)).tsum_eq
  rw [tsum_eq_single i] at h
  · rw [J,← frame_wave,← h]
    change Real.sqrt ((K i ^ 2 * coefficient (TorusAtlas.tone (LatticeAtlas.site i) i.2.2) i)^2)
      = K i ^ 2
    rw [tone_coeff,mode_index,if_pos rfl,mul_one,Real.sqrt_sq (sq_nonneg _)]
  · intro j hj
    change (K j ^ 2 * coefficient (TorusAtlas.tone (LatticeAtlas.site i) i.2.2) j)^2 = 0
    rw [tone_coeff,mode_index,if_neg hj,mul_zero,zero_pow (by decide : 2 ≠ 0)]

private theorem axis_deriv_smul (i : I) (r : ℝ) (A : Tensor R) :
    dT chart i (r • A) = r • dT chart i A := by
  funext j k
  exact Derivation.map_smul _ _ _

private theorem axis_G_smul (r : ℝ) (A : Tensor R) : G (r • A) = |r| * G A := by
  apply (sq_eq_sq₀ (G_nonneg _) (mul_nonneg (abs_nonneg r) (G_nonneg A))).mp
  simp only [G_sq_sum,axis_deriv_smul,M_smul,mul_pow,Finset.mul_sum]

private theorem axis_J_smul (r : ℝ) (A : Tensor R) : J (r • A) = |r| * J A := by
  apply (sq_eq_sq₀ (J_nonneg _) (mul_nonneg (abs_nonneg r) (J_nonneg A))).mp
  simp only [J_sq_sum,axis_deriv_smul,axis_G_smul,mul_pow,Finset.mul_sum]

theorem axis_H2_smul (r : ℝ) (A : Tensor R) : H2 (r • A) = |r| * H2 A := by
  simp only [H2,H1,M_smul,axis_G_smul,axis_J_smul,mul_add]

private theorem axis_M_zero : M 0 = 0 := by
  simpa using M_smul 0 0

private theorem axis_H2_zero : H2 0 = 0 := by
  simpa using axis_H2_smul 0 0

private theorem axis_M_basis (j : Fin 5) : M (basis j) = 1 := by
  rw [M,basis_pair,if_pos rfl,Real.sqrt_one]

private theorem axis_H2_basis (j : Fin 5) : H2 (basis j) = 1 := by
  have hd (i : I) : dT chart i (basis j) = 0 := by
    funext k l
    rw [dT,basis,TorusModuli.uniform,Derivation.map_smul,Derivation.map_one_eq_zero,smul_zero]
    rfl
  have hg : G (basis j) = 0 := by
    apply (sq_eq_sq₀ (G_nonneg _) le_rfl).mp
    simp [G_sq_sum,hd,axis_M_zero]
  have hj : J (basis j) = 0 := by
    apply (sq_eq_sq₀ (J_nonneg _) le_rfl).mp
    have hz : G 0 = 0 := by simpa using axis_G_smul 0 0
    simp [J_sq_sum,hd,hz]
  rw [H2,H1,axis_M_basis,hg,hj,add_zero,add_zero]

#print axioms storedQ_norm
#print axioms storedP_norm
#print axioms slot_J
#print axioms axis_H2_smul

private theorem axis_wave (i : Site) (k : Fin 2) :
    frame (wave i k) = atomTT (idx i k) := frame_wave (idx i k)

theorem storedQ_exact (i : Site) (k : Fin 2) (d : Input) (r : ℝ) :
    strength (d + r • storedQ i k) d =
      |r| * envelope (idx i 0) * (1 + K (idx i 0) + K (idx i 0)^2) := by
  simp only [strength,displacement,free,storedQ,Prod.snd_add,Prod.fst_add,
    Prod.smul_snd,Prod.smul_fst,add_sub_cancel_left,smul_zero,map_zero,map_smul,
    axis_wave,axis_H2_smul,axis_M_zero,add_zero,sub_self,abs_of_pos (envelope_pos _)]
  rw [H2,H1,slot_M,slot_G,slot_J,← mul_assoc]
  rfl

theorem storedP_exact (i : Site) (k : Fin 2) (d : Input) (r : ℝ) :
    strength (d + r • storedP i k) d = |r| * envelope (idx i 0) := by
  simp only [strength,displacement,free,storedP,Prod.snd_add,Prod.fst_add,
    Prod.smul_snd,Prod.smul_fst,add_sub_cancel_left,smul_zero,map_zero,map_smul,
    axis_wave,axis_H2_zero,M_smul,zero_add,abs_of_pos (envelope_pos _),slot_M,mul_one]
  rfl

theorem shearQ_exact (j : Fin 5) (d : Input) (r : ℝ) :
    strength (d + r • shearQ j) d = |r| := by
  simp only [strength,displacement,free,shearQ,Prod.snd_add,Prod.fst_add,
    Prod.smul_snd,Prod.smul_fst,add_sub_cancel_left,smul_zero,map_zero,map_smul,
    frame_shear,axis_H2_smul,axis_M_zero,add_zero,sub_self,axis_H2_basis,mul_one]

theorem shearP_exact (j : Fin 5) (d : Input) (r : ℝ) :
    strength (d + r • shearP j) d = |r| := by
  simp only [strength,displacement,free,shearP,Prod.snd_add,Prod.fst_add,
    Prod.smul_snd,Prod.smul_fst,add_sub_cancel_left,smul_zero,map_zero,map_smul,
    frame_shear,axis_H2_zero,M_smul,zero_add,axis_M_basis,mul_one]

theorem storedQ_strength (i : Site) (k : Fin 2) (d : Input) (r : ℝ) :
    strength (d + r • storedQ i k) d ≤ 3 * |r| * K (idx i 0)^2 * envelope (idx i 0) := by
  rw [storedQ_exact]
  have h := K_ge_one (idx i 0)
  calc
    _ ≤ |r| * envelope (idx i 0) * (3 * K (idx i 0)^2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (abs_nonneg _) (envelope_pos _).le)
    _ = _ := by ring

theorem storedP_strength (i : Site) (k : Fin 2) (d : Input) (r : ℝ) :
    strength (d + r • storedP i k) d ≤ 3 * |r| * K (idx i 0)^2 * envelope (idx i 0) := by
  refine le_trans ?_ (storedQ_strength i k d r)
  rw [storedP_exact,storedQ_exact]
  exact le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (envelope_pos _).le)
    (by nlinarith [K_ge_one (idx i 0)])

theorem shearQ_strength (j : Fin 5) (d : Input) (r : ℝ) :
    strength (d + r • shearQ j) d ≤ |r| := (shearQ_exact j d r).le

theorem shearP_strength (j : Fin 5) (d : Input) (r : ℝ) :
    strength (d + r • shearP j) d ≤ |r| := (shearP_exact j d r).le

#print axioms storedQ_exact
#print axioms storedP_exact
#print axioms shearQ_exact
#print axioms shearP_exact
#print axioms storedQ_strength
#print axioms storedP_strength
#print axioms shearQ_strength
#print axioms shearP_strength

end ADM.Quantum.Motion.Moving
