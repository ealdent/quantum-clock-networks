import GowdySpectrumPositive

/-!
# The symplectic diagonalizer is implementable on the full tower

For a positive form `F` of frequency `ν`, take the lower triangular
matrix with entries `r,0,s r,1/r` where `r² = F.pp / ν` and
`s = -F.sym / F.pp`. Its squared Bogoliubov coefficient is exactly
`(F.mean-ν)/(2ν)`.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


def tri (r s : ℝ) : Step := ⟨r,0,s*r,1/r⟩

theorem tri_det {r : ℝ} (hr : 0 < r) (s : ℝ) : (tri r s).det = 1 := by
  simp [Step.det,tri,hr.ne']

theorem tri_width (r s : ℝ) : width (tri r s) = 1/r^2 := by simp [width,tri]

theorem tri_shear {r : ℝ} (hr : 0 < r) (s : ℝ) : shear (tri r s) = s := by
  norm_num [shear,tri]
  field_simp

def radius (F : Form) := Real.sqrt (F.pp / frequency F)
def chirp (F : Form) := -F.sym / F.pp

def normalizer (F : Form) := tri (radius F) (chirp F)

structure Stable (F : Form) : Prop where
  pos : Positive F
  freq_pos : 0 < frequency F

variable {F : Form}

theorem Stable.det (h : Stable F) : frequency F ^ 2 = F.xx * F.pp - F.sym^2 := by
  rw [h.pos.sq,F.pair_sq,sub_sub_cancel,Form.det]

theorem Stable.pp (h : Stable F) : 0 < F.pp := by
  have ht := h.pos.1
  unfold Form.mean at ht
  have hd : 0 < F.xx * F.pp := by nlinarith [h.det,sq_pos_of_pos h.freq_pos,sq_nonneg F.sym]
  rcases mul_pos_iff.mp hd with h0 | h0
  · exact h0.2
  · linarith [h0.1,h0.2]

theorem Stable.radius_pos (h : Stable F) : 0 < radius F :=
  Real.sqrt_pos.mpr (div_pos h.pp h.freq_pos)

theorem Stable.radius_sq (h : Stable F) : frequency F * (radius F)^2 = F.pp := by
  rw [radius,Real.sq_sqrt (div_pos h.pp h.freq_pos).le,mul_div_cancel₀ _ h.freq_pos.ne']

theorem Stable.chirp_eq (h : Stable F) : F.pp * chirp F = -F.sym :=
  mul_div_cancel₀ _ h.pp.ne'

theorem Stable.pp_eq (h : Stable F) : F.pp / (radius F)^2 = frequency F :=
  (div_eq_iff (pow_ne_zero _ h.radius_pos.ne')).mpr h.radius_sq.symm

theorem Stable.xx_eq (h : Stable F) :
    (F.xx + 2 * F.sym * chirp F + F.pp * (chirp F)^2) * (radius F)^2 = frequency F := by
  have hq : F.xx + 2 * F.sym * chirp F + F.pp * (chirp F)^2 =
      frequency F ^ 2 / F.pp := by
    rw [h.det,chirp]
    have hp := h.pp
    field_simp
    ring
  rw [hq,div_mul_eq_mul_div,div_eq_iff h.pp.ne']
  linear_combination frequency F * h.radius_sq

theorem Stable.diag_det (h : Stable F) : (normalizer F).det = 1 := tri_det h.radius_pos _

theorem Stable.beta (h : Stable F) :
    2 * frequency F * ‖(normalizer F).beta‖ ^ 2 = F.mean - frequency F := by
  have hq : frequency F * ((chirp F * radius F)^2 + (1 / radius F)^2) = F.xx := by
    rw [mul_pow,div_pow,one_pow,mul_add,← mul_assoc,mul_comm (frequency F) ((chirp F)^2),
      mul_assoc,h.radius_sq]
    have hr : 1 / (radius F)^2 = frequency F / F.pp := by
      rw [div_eq_div_iff (pow_ne_zero _ h.radius_pos.ne') h.pp.ne',one_mul,h.radius_sq]
    rw [hr,chirp]
    have hp := h.pp
    field_simp
    linear_combination h.det
  have he := (normalizer F).beta_energy
  rw [h.diag_det] at he
  simp only [normalizer,tri] at he
  unfold Form.mean normalizer tri
  linear_combination (frequency F / 2) * he + hq / 2 + h.radius_sq / 2

namespace Strict
variable {A : Prescription} (h : Strict A)

include h in
theorem stable (i : ℕ) : Stable (A.F i) := ⟨h.pos i,h.pos_freq i⟩

include h in
theorem beta_sum : Summable (fun i => ‖(normalizer (A.F i)).beta‖^2) := by
  obtain ⟨δ,hδ,hf⟩ := h.gap
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    (h.toForward.loss_summable.mul_left ((2*δ)⁻¹))
  intro i
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity),← (h.stable i).beta,mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf i) (by norm_num))
    (sq_nonneg _)

def one (i : ℕ) := U (normalizer (A.F i)) (h.stable i).diag_det
def two (i : ℕ) := Weyl.pair (h.one i) (h.one i)

theorem allowed : Restricted Position₂.h h.two := by
  refine Restricted.of_overlap (fun i => 1/‖(normalizer (A.F i)).alpha‖)
    (fun i => pair_U_overlap _ (h.stable i).diag_det)
    (fun _ => one_div_nonneg.mpr (norm_nonneg _)) ?_
  exact (pair_deficit_iff _ (fun i => (h.stable i).diag_det)).mpr h.beta_sum

def changeBasis : Op Sector := implement Position₂.h h.two h.allowed

theorem commutes (θ : ℕ → ℝ) (x : Sector) :
    rotate θ (h.changeBasis x) = h.changeBasis (rotate θ x) := by
  have hc (n : ℕ) : rotate θ (cutoff Position₂.h h.two n x) =
      cutoff Position₂.h h.two n (rotate θ x) := by
    let T := cutoff Position₂.h h.two n
    have e : T.trans (rotate θ) = (rotate θ).trans T := by
      apply ket_ext
      intro f
      simp only [T,LinearIsometryEquiv.trans_apply,cutoff_ket,rotate_ket]
      apply congrArg ket
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ Finset.range n
      · simp only [Position₂.rotated,change_apply,if_pos hi]
        exact R_commute _ _ (h.stable i).diag_det _
      · simp only [Position₂.rotated,change_apply,if_neg hi]
    exact DFunLike.congr_fun e x
  have ha := (rotate θ).continuous.continuousAt.tendsto.comp
    (implement_tendsto _ _ h.allowed x)
  exact tendsto_nhds_unique (ha.congr' (Eventually.of_forall hc))
    (implement_tendsto _ _ h.allowed (rotate θ x))

theorem preserves (x : Sector) : h.changeBasis x ∈ fixed ↔ x ∈ fixed := by
  simp only [mem_fixed,shift,h.commutes,h.changeBasis.injective.eq_iff]

end Strict
#print axioms Stable.beta
#print axioms Strict.allowed
#print axioms Strict.commutes
#print axioms Strict.preserves
end ADM.Gowdy.Operator.Spectrum
