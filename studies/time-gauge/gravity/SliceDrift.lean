import SliceLandau
import TorusUnitaryDuhamel

/-! # Motion of a bounded Heisenberg observable forces a commutator -/
noncomputable section
namespace ADM.Slice
open Set
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
set_option maxHeartbeats 640000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {h C b : ℝ} {Y : E →L[ℂ] E}

/-- Heisenberg evolution of a time-independent observable, based at time zero. -/
def view (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) (t : ℝ) :=
  A.U h⁻¹ t 0 * Y * A.U h⁻¹ 0 t

/-- The Heisenberg velocity for Planck parameter h. -/
def velocity (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) (t : ℝ) :=
  (Complex.I * (h⁻¹ : ℝ)) • view A h (A.H t * Y - Y * A.H t) t

@[simp] theorem view_zero (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) :
    view A h Y 0 = Y := by simp [view]

theorem view_mul (A : Path E) (h : ℝ) (X Y : E →L[ℂ] E) (t : ℝ) :
    view A h (X * Y) t = view A h X t * view A h Y t := by
  simp only [view,mul_assoc]
  rw [← mul_assoc (A.U h⁻¹ 0 t) (A.U h⁻¹ t 0),A.U_mul,A.U_self,one_mul]

theorem view_sub (A : Path E) (h : ℝ) (X Y : E →L[ℂ] E) (t : ℝ) :
    view A h (X - Y) t = view A h X t - view A h Y t := by
  simp only [view,mul_sub,sub_mul]

theorem view_selfAdjoint (A : Path E) (h : ℝ) (hY : IsSelfAdjoint Y) (t : ℝ) :
    IsSelfAdjoint (view A h Y t) := by
  unfold IsSelfAdjoint at hY ⊢
  simp only [view,star_mul,A.U_star,hY,mul_assoc]

private theorem unitary_bound (A : Path E) (h s t : ℝ) (X : E →L[ℂ] E) :
    ‖A.U h⁻¹ t s * X * A.U h⁻¹ s t‖ ≤ ‖X‖ := by
  calc
    _ ≤ ‖A.U h⁻¹ t s * X‖ * ‖A.U h⁻¹ s t‖ := norm_mul_le _ _
    _ ≤ ‖A.U h⁻¹ t s * X‖ := mul_le_of_le_one_right (norm_nonneg _) (A.U_norm_le _ _ _)
    _ ≤ ‖A.U h⁻¹ t s‖ * ‖X‖ := norm_mul_le _ _
    _ ≤ ‖X‖ := mul_le_of_le_one_left (norm_nonneg _) (A.U_norm_le _ _ _)

theorem view_norm (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) (t : ℝ) :
    ‖view A h Y t‖ = ‖Y‖ := by
  refine le_antisymm (unitary_bound A h 0 t Y) ?_
  have he := unitary_bound A h t 0 (view A h Y t)
  simp only [view,mul_assoc] at he
  rw [A.U_mul,A.U_self,mul_one,← mul_assoc,A.U_mul,A.U_self,one_mul] at he
  exact he

theorem view_deriv (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (view A h Y) (velocity A h Y t) t := by
  have hd := ((A.U_reverse_derivative h⁻¹ t 0).mul_const Y).mul (A.U_derivative h⁻¹ 0 t)
  change HasDerivAt (view A h Y)
    (-(A.U h⁻¹ t 0 * A.generator h⁻¹ t) * Y * A.U h⁻¹ 0 t +
      A.U h⁻¹ t 0 * Y * (A.generator h⁻¹ t * A.U h⁻¹ 0 t)) t at hd
  rw [neg_mul,neg_mul,add_comm,← sub_eq_add_neg,← mul_assoc,← sub_mul,
    mul_assoc (A.U h⁻¹ t 0),mul_assoc (A.U h⁻¹ t 0) (A.generator h⁻¹ t),← mul_sub,
    Quantum.TorusUnitary.Path.generator,neg_mul,mul_smul_comm,smul_mul_assoc,
    ← smul_sub,neg_smul,← smul_neg,neg_sub,mul_smul_comm,smul_mul_assoc] at hd
  exact hd

theorem velocity_continuous (A : Path E) (h : ℝ) (Y : E →L[ℂ] E) :
    Continuous (velocity A h Y) :=
  (((A.U_reverse_continuous h⁻¹ 0).mul ((A.continuous.mul continuous_const).sub
    (continuous_const.mul A.continuous))).mul (A.U_continuous h⁻¹ 0)).const_smul _

theorem velocity_eq (A : Path E) (hh : h ≠ 0) (Y : E →L[ℂ] E) (t : ℝ) :
    (-Complex.I * (h : ℂ)) • velocity A h Y t =
      view A h (A.H t) t * view A h Y t - view A h Y t * view A h (A.H t) t := by
  rw [velocity,smul_smul,Complex.ofReal_inv,mul_mul_mul_comm,neg_mul,
    Complex.I_mul_I,neg_neg,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh),
    one_mul,one_smul,view_sub,view_mul,view_mul]

/-- Instantaneous estimate in operator norm. -/
theorem velocity_bound (A : Path E) (hh : 0 < h) (hY : IsSelfAdjoint Y) (t : ℝ) :
    h * ‖velocity A h Y t‖^2 ≤
      2 * ‖A.H t‖ * ‖view A h Y t * velocity A h Y t - velocity A h Y t * view A h Y t‖ := by
  have hd := landau (view A h (A.H t) t) (view_selfAdjoint A h hY t)
  have hs : ‖-Complex.I * (h : ℂ)‖ = h := by
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hh]
  rw [← velocity_eq A hh.ne' Y t,norm_smul,hs,view_norm,mul_smul_comm,smul_mul_assoc,
    ← smul_sub,norm_smul,hs] at hd
  apply (mul_le_mul_iff_right₀ hh).mp
  convert hd using 1 <;> ring

/-- The witness is a time of maximal speed. The Hamiltonian norm and
the commutator are both read at this same time. -/
theorem drift_point (A : Path E) (hh : 0 < h) (hY : IsSelfAdjoint Y) (t : ℝ) :
    ∃ r ∈ uIcc 0 t, h * ‖view A h Y t - Y‖^2 ≤
      2 * |t|^2 * ‖A.H r‖ *
        ‖view A h Y r * velocity A h Y r - velocity A h Y r * view A h Y r‖ := by
  obtain ⟨r,hr,hmax⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := t)).exists_isMaxOn
    ⟨0,left_mem_uIcc⟩ (velocity_continuous A h Y).norm.continuousOn
  have hn := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := view A h Y) (f' := velocity A h Y) (C := ‖velocity A h Y r‖)
    (fun x _ => (view_deriv A h Y x).hasDerivWithinAt)
    (fun x hx => hmax hx) left_mem_uIcc right_mem_uIcc
  rw [view_zero,sub_zero,Real.norm_eq_abs] at hn
  refine ⟨r,hr,?_⟩
  calc
    _ ≤ h * (‖velocity A h Y r‖ * |t|)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hh.le
    _ = |t|^2 * (h * ‖velocity A h Y r‖^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (velocity_bound A hh hY r)
      (sq_nonneg |t|)).trans_eq (by ring)

theorem drift_witness (A : Path E) (hh : 0 < h) (hY : IsSelfAdjoint Y) (t : ℝ)
    (hc : ∀ r ∈ uIcc 0 t, ‖A.H r‖ ≤ C) :
    ∃ r ∈ uIcc 0 t, h * ‖view A h Y t - Y‖^2 ≤
      2 * |t|^2 * C * ‖view A h Y r * velocity A h Y r - velocity A h Y r * view A h Y r‖ := by
  obtain ⟨r,hr,he⟩ := drift_point A hh hY t
  exact ⟨r,hr,he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hc r hr) (by positivity)) (norm_nonneg _))⟩

/-- Uniform commutator bound implies a displacement bound in either
time orientation. No positive lower bound for C or b is required. -/
theorem drift (A : Path E) (hh : 0 < h) (hY : IsSelfAdjoint Y) (t : ℝ)
    (hc : ∀ r ∈ uIcc 0 t, ‖A.H r‖ ≤ C)
    (hb : ∀ r ∈ uIcc 0 t,
      ‖view A h Y r * velocity A h Y r - velocity A h Y r * view A h Y r‖ ≤ b) :
    h * ‖view A h Y t - Y‖^2 ≤ 2 * |t|^2 * C * b := by
  obtain ⟨r,hr,he⟩ := drift_witness A hh hY t hc
  have hC := (norm_nonneg _).trans (hc r hr)
  exact he.trans (mul_le_mul_of_nonneg_left (hb r hr) (by positivity))

theorem drift_zero (A : Path E) (hh : 0 < h) (hY : IsSelfAdjoint Y) (t : ℝ)
    (hc : ∀ r ∈ uIcc 0 t, Commute (view A h Y r) (velocity A h Y r)) :
    view A h Y t = Y := by
  obtain ⟨r,hr,he⟩ := drift_point A hh hY t
  rw [(hc r hr).eq,sub_self,norm_zero,mul_zero] at he
  have hz := le_of_mul_le_mul_left (he.trans_eq (mul_zero h).symm) hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hz (sq_nonneg _))))

#print axioms drift_point
#print axioms drift_witness
#print axioms drift
#print axioms drift_zero
#print axioms view_norm
#print axioms view_deriv
#print axioms velocity_bound

end ADM.Slice
