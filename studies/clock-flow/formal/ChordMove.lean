import ClockFlow.TubeFrame

/-! Move any chosen interior point to any other while fixing the
endpoints. Near zero the whole real chord moves uniformly little. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}
variable {F G : ℂ × ℂ → ℂ} {n : ℕ}

theorem reach (u : x ∈ Ioo (0:ℝ) 1) (v : y ∈ Ioo (0:ℝ) 1) :
    ∃ a : ℝ, |a| < 1 ∧ tilt a x=y := by
  have r := mul_pos u.1 (sub_pos.mpr v.2)
  have t := mul_pos v.1 (sub_pos.mpr u.2)
  have d : 0 < x+y-2*x*y := by linarith
  let a := (y-x)/(x+y-2*x*y)
  have p : |a| < 1 := by
    unfold a
    rw [abs_div,abs_of_pos d,div_lt_iff₀ d,abs_lt]
    constructor <;> linarith
  refine ⟨a,p,?_⟩
  rw [tilt,div_eq_iff (lower p (Ioo_subset_Icc_self u)).ne']
  have j : a*(x+y-2*x*y)=y-x := div_mul_cancel₀ _ d.ne'
  linarith only [j]

theorem near (u : x ∈ Icc (0:ℝ) 1) (v : |a| < 1/2) : |tilt a x-x| ≤ 4*|a| := by
  have d : 1/2 ≤ 1+a*(2*x-1) := by
    obtain ⟨g,l⟩ := abs_lt.mp v
    nlinarith [u.1,u.2]
  have t : x*(1-x) ≤ 1 := by nlinarith [sq_nonneg (x-1)]
  have b := lower (by linarith : |a|<1) u
  rw [tilt,div_sub' b.ne',abs_div,abs_of_pos b,div_le_iff₀ b,
    show (1+a)*x-(1+a*(2*x-1))*x=2*a*(x*(1-x)) by ring,
    abs_mul,abs_of_nonneg (mul_nonneg u.1 (sub_nonneg.mpr u.2)),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [abs_nonneg a]

def Silent (F G : ℂ × ℂ → ℂ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    |y-x| < r → F (x,y) = G (x,y)

theorem real_patch (l : Silent F G) (p : Face 1 F) (q : Face (-1) G) (n : ℕ) :
    ∃ᶠ d in 𝓝[≠] (0:ℂ), frame 1 n F d=frame (-1) n G d := by
  have t : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds),?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.mpr (ne_of_gt hx)
  obtain ⟨r,h,s⟩ := l
  apply t.frequently
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (1/2:ℝ) (r/4) by positivity)] with a ha
  obtain ⟨m,k⟩ := lt_min_iff.mp ha.2
  have z : |a| < 1/2 := by rwa [abs_of_pos ha.1]
  have y : |a| < 1 := by linarith
  rw [p.recover n y,q.recover n y,moment,moment]
  apply intervalIntegral.integral_congr
  intro x u
  rw [uIcc_of_le zero_le_one] at u
  have f : |tilt a x-x| < r := by
    apply (near u z).trans_lt
    rw [abs_of_pos ha.1]; linarith
  simp only [s x u _ (tilt_moves y u) f]

theorem equal_moments (l : Silent F G) (p : Face 1 F) (q : Face (-1) G)
    (u : |a|<1) (n : ℕ) : moment n F a = moment n G a := by
  have t := (p.edge n).eqOn_of_preconnected_of_frequently_eq (q.edge n) connected zero_oval
    (real_patch l p q n) ((real_oval a).mpr u)
  rwa [p.recover n u,q.recover n u] at t

end ClockFlow.Tube
