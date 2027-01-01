import GowdyVolumeAccelExpansion
import GowdyVolumeRotorPhysical

/-! # Two opposite witnesses uniform in the initial time

A vector x with zero quadratic value but a positive matrix element to
y permits either sign by adding a suitable real multiple of x to y.
The same multiple works for all times when the two coefficients of
the off-diagonal entry are positive.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp Filter Real VolumeRotor
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem perturb {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    {x : E} (hx : mean T x = 0) (y : E) (r : ℝ) :
    mean T (y + (r:ℂ) • x) = mean T y + 2 * r * (⟪y,T x⟫_ℂ).re := by
  have hs : ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ := hT.isSymmetric _ _
  unfold mean at *
  rw [map_add,map_smul,inner_add_right,inner_add_left,inner_add_left,inner_smul_left,
    inner_smul_left,inner_smul_right,inner_smul_right,← hs,← inner_conj_symm (T x) y,
    Complex.conj_ofReal]
  simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.conj_re,hx]
  ring

omit [CompleteSpace E] in
theorem normalize_sign {T : E →L[ℂ] E} {x : E} {s : ℝ} (h : 0 < s * mean T x) :
    ‖unitVector x‖ = 1 ∧ 0 < s * mean T (unitVector x) := by
  have hx : x ≠ 0 := by rintro rfl; simp [mean] at h
  refine ⟨unitVector_norm hx,?_⟩
  have hp : 0 < ‖(‖x‖ : ℂ)⁻¹‖ := norm_pos_iff.mpr
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)))
  rw [unitVector,mean_smul,mul_left_comm]
  exact mul_pos (sq_pos_of_pos hp) h

private theorem choose_coefficient {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (u v : ℝ) :
    ∃ r : ℝ, 0 < u + 2*r*α ∧ 0 < v + 2*r*β := by
  obtain ⟨r,h⟩ := exists_gt (max (-u/(2*α)) (-v/(2*β)))
  have h₁ := (div_lt_iff₀ (by positivity : 0 < 2*α)).mp ((le_max_left _ _).trans_lt h)
  have h₂ := (div_lt_iff₀ (by positivity : 0 < 2*β)).mp ((le_max_right _ _).trans_lt h)
  exact ⟨r,by linarith only [h₁],by linarith only [h₂]⟩

variable {A : Model E}

def Signed (A : Model E) (s : ℝ) : Prop :=
  ∃ u : E, ‖u‖ = 1 ∧ ∀ b : ℝ, 0 < s * mean (numerator A b) u

theorem signs (S : Expansion A) {x y : E} {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hx : ∀ b : ℝ, mean (numerator A b) x = 0)
    (hy : ∀ b : ℝ, (⟪y,numerator A b x⟫_ℂ).re = α + (exp b)^2 * β)
    {s : ℝ} (hs : s^2 = 1) : Signed A s := by
  let T := (2:ℝ) • S.weight + bracket S.drift S.weight
  obtain ⟨r,hr,hq⟩ := choose_coefficient ha hb (s * mean S.initial y) (s * mean T y)
  let u := y + ((s*r:ℝ):ℂ) • x
  have h (b : ℝ) : 0 < s * mean (numerator A b) u := by
    dsimp only [u]
    rw [perturb (S.numerator_sa b) (hx b),hy b,
      S.numerator_eq,mean_add,mean_scale]
    have hp := add_pos hr (mul_pos (sq_pos_of_pos (exp_pos b)) hq)
    refine hp.trans_eq ?_
    dsimp only [T]
    linear_combination -(2 * r * (α + exp b ^ 2 * β)) * hs
  exact ⟨unitVector u,(normalize_sign (h 0)).1,fun b => (normalize_sign (h b)).2⟩

theorem initial_signs (S : Expansion A) {x : E} (hx : mean S.initial x = 0)
    (hn : S.initial x ≠ 0) {s : ℝ} (hs : s ^ 2 = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ᶠ b in atBot, 0 < s * mean (numerator A b) u := by
  have hp : 0 < (⟪S.initial x,S.initial x⟫_ℂ).re := by
    rw [show (⟪S.initial x,S.initial x⟫_ℂ).re = ‖S.initial x‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) _]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  obtain ⟨r,hr,_⟩ := choose_coefficient hp one_pos (s * mean S.initial (S.initial x)) 0
  let u := S.initial x + ((s*r:ℝ):ℂ) • x
  have h : 0 < s * mean S.initial u := by
    dsimp only [u]
    rw [perturb S.initial_sa hx]
    refine hr.trans_eq ?_
    linear_combination -(2 * r * (⟪S.initial x,S.initial x⟫_ℂ).re) * hs
  obtain ⟨hu,hh⟩ := normalize_sign h
  exact ⟨unitVector u,hu,((tendsto_const_nhds (x := s)).mul
    (S.acceleration_limit (unitVector u))).eventually (lt_mem_nhds hh)⟩

#print axioms perturb
#print axioms normalize_sign
#print axioms Signed
#print axioms signs
#print axioms initial_signs
end ADM.Gowdy.VolumeAccel
