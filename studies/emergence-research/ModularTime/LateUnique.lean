import ModularTime.LateSaddle

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {z v : SeqR} {a : ℝ}

theorem avg_abs (d : InHalf μ) (f : ℝ → ℝ) (c : Continuous f) (r : ℝ)
    (b : ∀ x ∈ halfBand, |f x| ≤ r) :
    |∫ x, f x ∂μ| ≤ μ.real univ*r := by
  have w := integral_mono_ae (d.int c) (integrable_const r)
    (d.mono fun x hx => (abs_le.mp (b x hx)).2)
  have l := integral_mono_ae (integrable_const (-r)) (d.int c)
    (d.mono fun x hx => (abs_le.mp (b x hx)).1)
  rw [integral_const,smul_eq_mul] at w l
  rw [mul_neg] at l
  exact abs_le.mpr ⟨l,w⟩

def diff (μ ν : Measure ℝ) (f : ℝ → ℝ) := (∫ x, f x ∂μ) - ∫ x, f x ∂ν

theorem diff_test (m : InHalf μ) (n : InHalf ν) : Test (diff μ ν) where
  add f g cf cg := by
    simp only [diff,integral_add (m.int cf) (m.int cg),integral_add (n.int cf) (n.int cg)]
    ring
  scale c f := by simp only [diff,integral_const_mul,mul_sub]
  bound := by
    refine ⟨μ.real univ + ν.real univ + 1,by positivity,?_⟩
    intro f cf r b
    have p := (abs_nonneg _).trans (b 1 ⟨half_le,le_rfl⟩)
    exact (abs_sub _ _).trans ((add_le_add (avg_abs m _ cf _ b) (avg_abs n _ cf _ b)).trans
      (by linarith))

theorem shift_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (w : Summable v) (t : SeqR) :
    (∫ x, wave v t x ∂μ) = ∑' k, v k * echo μ (t k) := by
  let F := fun (k : ℕ) (x : ℝ) => v k*tone (t k) x
  have p (k : ℕ) : Integrable (F k) μ :=
    (SpectrumTest.integrable_cos μ (t k)).const_mul _
  have s : Summable fun k => ∫ x, ‖F k x‖ ∂μ := by
    refine (w.abs.mul_left (μ.real univ)).of_norm_bounded fun k => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h := integral_mono (p k).norm (integrable_const |v k|) (wave_le v t k)
    simpa [integral_const,smul_eq_mul] using h
  have h := integral_tsum_of_summable_integral_norm p s
  simpa only [F,wave,tone,echo,integral_const_mul] using h.symm

theorem Narrow.complete (h : Narrow z) (m : InHalf μ) (n : InHalf ν)
    (d : μ.real univ = ν.real univ) (s : ∀ k, echo μ (shifted z k) = echo ν (shifted z k)) :
    μ = ν := by
  have e : diff μ ν (fun _ => 1) = 0 := by simp [diff,integral_const,d]
  have k (j : ℕ) : diff μ ν (tone (freq j)) = 0 := by
    obtain ⟨w,r,_,b,y⟩ := h.represent j
    have u := wave_cont b.sum (shifted z)
    have gm (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hr : InHalf ρ) :
        (∫ x, tone (freq j) x ∂ρ) =
          ρ.real univ * r + ∑' k, w k * echo ρ (shifted z k) := by
      have eq : tone (freq j) =ᵐ[ρ] fun x => r + wave w (shifted z) x := hr.mono y
      rw [integral_congr_ae eq,integral_add (integrable_const _) (hr.int u),
        integral_const,smul_eq_mul,shift_integral _ b.sum]
    rw [diff,gm μ m,gm ν n,d]
    simp_rw [s]
    rw [sub_self]
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact sub_eq_zero.mp ((diff_test m n).zero e k f.continuous)

end ModularTime.Alarm

