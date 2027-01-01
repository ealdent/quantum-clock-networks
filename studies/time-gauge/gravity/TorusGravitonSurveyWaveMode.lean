import TorusGravitonSurveyWaveBase

/-! # Determinant protection for arbitrary launch and readout offsets -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Real (exp sin cos)
open Edge (aa bb cc dd angle)
set_option maxHeartbeats 1200000

variable {k : ℝ}

/-- The determinant keeps the vacuum projective coordinate in the disk.
The two real columns are respectively the real and imaginary data. -/
theorem disk_gap (hk : k ≠ 0) (x t : ℝ) :
    ‖diskDen k x t‖^2 - ‖diskNum k x t‖^2 = 4 := by
  simp only [diskDen,diskNum,diskQ,diskP,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.I_mul_re,Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination 4 * Edge.det hk x t

theorem disk_den_bound (hk : k ≠ 0) (x t : ℝ) : 2 ≤ ‖diskDen k x t‖ := by
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  linarith only [disk_gap hk x t,sq_nonneg ‖diskNum k x t‖]

theorem disk_den_ne (hk : k ≠ 0) (x t : ℝ) : diskDen k x t ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (disk_den_bound hk x t))

theorem disk_num_lt_den (hk : k ≠ 0) (x t : ℝ) : ‖diskNum k x t‖ < ‖diskDen k x t‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [disk_gap hk x t]

theorem disk_inside (hk : k ≠ 0) (x t : ℝ) : ‖disk k x t‖ < 1 := by
  rw [disk_eq,norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (disk_den_ne hk x t))).mpr (disk_num_lt_den hk x t)

theorem disk_continuousAt {z : ℝ × ℝ × ℝ} (hk : z.1 ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => disk p.1 p.2.1 p.2.2) z := by
  have hk₂ := pow_ne_zero 2 hk
  unfold disk
  refine ContinuousAt.div ?_ ?_ (disk_den_ne hk z.2.1 z.2.2)
  all_goals
    unfold aa bb cc dd angle
    fun_prop (disch := assumption)

theorem disk_continuous :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => disk p.1 p.2.1 p.2.2) {p | p.1 ≠ 0} :=
  fun z hz => (disk_continuousAt (z:=z) hz).continuousWithinAt

private theorem reference_pair (hk : k ≠ 0) (t : ℝ) :
    diskQ k 0 t = q k t ∧ diskP k 0 t = p k t := by
  have hc := Complex.ofReal_ne_zero.mpr hk
  simp only [diskQ,diskP,aa,bb,cc,dd,angle,q,p,waveH,waveP,waveAngle,
    neg_zero,zero_sub,zero_add,sub_zero,Real.exp_zero,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_neg,
    Complex.ofReal_div,Complex.ofReal_one]
  constructor <;> field_simp
  ring

/-- The vacuum previously evolved from zero is exactly the same solution. -/
theorem disk_zero (k t : ℝ) (hk : k ≠ 0) : disk k 0 t = v k t := by
  obtain ⟨hq,hp⟩ := reference_pair hk t
  rw [disk_eq,diskNum,diskDen,hq,hp]
  rfl

#print axioms disk_gap
#print axioms disk_den_bound
#print axioms disk_den_ne
#print axioms disk_inside
#print axioms disk_continuous
#print axioms disk_zero

end ADM.Quantum.Osgood.Pair.Survey
