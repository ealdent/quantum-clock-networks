import SliceLinearLimitRows

/-! # The two equal effects and an exact scalar family -/
noncomputable section
namespace ADM.Slice.Accuracy.Limit
open Pair Filter Cone Set
open Sample.Binary (coord cross)
open scoped Topology InnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {f : Frame} {c : ℝ} {hc : 0 < c} {z : Jet}

def bias (p : ℝ) : Bool → ℝ
  | false => p
  | true => 1-p

def weights (p : ℝ) (i : Bool) : Op ℂ := (bias p i : ℂ) • (1 : Op ℂ)

def coin {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) : Device Bool where
  H := ℂ
  effect := weights p
  self i := by rw [IsSelfAdjoint,weights,star_smul,Complex.star_def,Complex.conj_ofReal,star_one]
  pos i x := by
    rw [weights,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      inner_smul_right,Complex.re_ofReal_mul]
    have he : (⟪x,x⟫_ℂ).re = ‖x‖^2 := by
      simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜:=ℂ) x
    rw [he]
    exact mul_nonneg (show 0 ≤ bias p i by cases i; exact hp; exact sub_nonneg.mpr hu)
      (sq_nonneg _)
  total := by
    rw [Fintype.sum_bool,weights,weights,← add_smul,← Complex.ofReal_add,bias,bias,
      sub_add_cancel,Complex.ofReal_one,one_smul]

theorem coin_overlap {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ‖(coin hp hu).effect false * (coin hp hu).effect true‖ = p*(1-p) := by
  change ‖weights p false * weights p true‖ = _
  rw [weights,weights,bias,bias,smul_mul_assoc,one_mul,norm_smul,norm_smul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg hp,Real.norm_of_nonneg (sub_nonneg.mpr hu),
    norm_one,mul_one]

def fair : Device Bool := coin (p:=1/2) (by norm_num) (by norm_num)

theorem fair_half (i : Bool) : fair.effect i = (1/2 : ℂ) • (1 : Op ℂ) := by
  change weights (1/2) i = _
  cases i <;> norm_num [weights,bias]

theorem fair_product : fair.effect false * fair.effect true = (1/4 : ℂ) • (1 : Op ℂ) := by
  rw [fair_half,fair_half,smul_mul_assoc,one_mul,smul_smul]
  norm_num

theorem fair_overlap : ‖fair.effect false * fair.effect true‖ = 1/4 := by
  rw [fair,coin_overlap]
  norm_num

theorem fair_residual (T : Test (family f hc)) (i₀ : Bool) (h : ℝ) (v : ℂ) :
    residual T fair.effect i₀ h v =
      ((-(h^2 / 4 * (1-c⁻¹)^2 * response T):ℝ):ℂ) * v := by
  rw [residual_eq fair.total,fair_product]
  change ((-(h^2 * (1-c⁻¹)^2 * response T):ℝ):ℂ) * ((1/4 : ℂ) * v) = _
  push_cast
  ring

theorem fair_not_exact (hc : 0 < c) (hne : c ≠ 1) (hf : f.dom.Nonempty)
    (i₀ : Bool) {h : ℝ} (hh : h ≠ 0) :
    ¬ Ensemble.Exact (family f hc) i₀ fair.effect h := by
  intro he
  have hfd := (Cone.sharp_iff fair.self fair.pos fair.total hh (labels hc hne hf)).mp he
  have hn := fair_overlap
  rw [hfd false true,if_neg (by decide : false ≠ true),norm_zero] at hn
  norm_num at hn

/-- On the same physical line the half effect stays far from every
idempotent, even when the two geometries are arbitrarily close. -/
theorem fair_distance (Q : Op fair.H) (hQ : Q*Q = Q) (i : Bool) :
    1/2 ≤ ‖Q - fair.effect i‖ := by
  rw [fair_half]
  letI : Nontrivial fair.H := (inferInstance : Nontrivial ℂ)
  change 1/2 ≤ ‖Q - (1/2 : ℂ) • (1 : Op fair.H)‖
  by_cases hz : Q = 0
  · rw [hz,zero_sub,norm_neg,norm_smul,norm_one,mul_one]
    norm_num
  have hn : 1 ≤ ‖Q‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    rw [mul_one]
    simpa only [hQ] using norm_mul_le Q Q
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_smul,norm_one,mul_one]
  norm_num
  linarith only [hn]

#print axioms coin_overlap
#print axioms fair_product
#print axioms fair_overlap
#print axioms fair_residual
#print axioms fair_not_exact
#print axioms fair_distance
end ADM.Slice.Accuracy.Limit
