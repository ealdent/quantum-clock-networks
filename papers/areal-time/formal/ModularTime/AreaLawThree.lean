import ModularTime.AreaLawWidths

/-! A sum of squares for three consecutive acceptable ticks. Equality identifies
the minimizing amplitude in any complex Hilbert space. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def gap : ℝ := (√129-1)/4
def ratio : ℝ := (√129+1)/16

theorem gap_pos : 1/2 < gap := by
  unfold gap
  have h : (3:ℝ) < √129 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

theorem ratio_mul : gap*ratio=2 := by
  unfold gap ratio
  linarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 129)]

def imbalance (p : Fin 3 → E) :=
  p 1 - (ratio:ℂ) • (p 0 + p 2)

theorem imbalance_sq (p : Fin 3 → E) :
    ‖imbalance p‖^2 = ‖p 1‖^2 -
      2*ratio*(RCLike.re ⟪p 0,p 1⟫_ℂ+RCLike.re ⟪p 2,p 1⟫_ℂ) +
      ratio^2*(‖p 0‖^2+2*RCLike.re ⟪p 0,p 2⟫_ℂ+‖p 2‖^2) := by
  have hs (z : ℂ) : RCLike.re ((ratio:ℂ) * z) = ratio*RCLike.re z := by
    change ((ratio:ℂ)*z).re = ratio*z.re
    simp
  rw [imbalance,norm_sub_sq (𝕜:=ℂ),norm_smul,mul_pow,norm_add_sq (𝕜:=ℂ),
    Complex.norm_real,Real.norm_eq_abs,sq_abs,inner_smul_right,
    inner_add_right,hs,map_add,inner_re_symm (p 1) (p 0),
    inner_re_symm (p 1) (p 2)]
  ring

theorem three_squares (p : Fin 3 → E) :
    moment p = (π^2/3-gap)*mass p + gap*‖imbalance p‖^2 +
      ((gap-1/2)/2)*‖p 0-p 2‖^2 := by
  rw [three_moment,imbalance_sq,mass,Fin.sum_univ_three,norm_sub_sq (𝕜:=ℂ)]
  have hl : gap = 4*ratio-1/2 := by unfold gap ratio; ring
  have hr : gap*ratio^2 = 2*ratio := by rw [sq,← mul_assoc,ratio_mul]
  linear_combination
    (2*(RCLike.re ⟪p 0,p 1⟫_ℂ+RCLike.re ⟪p 2,p 1⟫_ℂ))*ratio_mul -
    (‖p 0‖^2+2*RCLike.re ⟪p 0,p 2⟫_ℂ+‖p 2‖^2)*hr +
    (‖p 0‖^2/2+‖p 2‖^2/2+RCLike.re ⟪p 0,p 2⟫_ℂ)*hl

theorem price_three (p : Fin 3 → E) (hp : mass p=1) :
    π^2/3-gap ≤ moment p := by
  rw [three_squares,hp,mul_one]
  have hg := gap_pos
  have hd : 0 ≤ gap-1/2 := sub_nonneg.mpr hg.le
  have ht : 0 ≤ gap := by linarith
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ gap*‖imbalance p‖^2)).trans
    (le_add_of_nonneg_right (by positivity))

end ModularTime.Gowdy.HistoryReader.Angles
