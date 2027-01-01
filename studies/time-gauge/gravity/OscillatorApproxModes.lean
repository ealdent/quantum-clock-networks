import OscillatorApproxGap

/-! # High-frequency limits of the local number operator on the common core -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

open HJ.Oscillation

/-- Cylindrical differentiation is continuous in the weak label topology
on fixed polynomials. Any linear map can be applied before taking the limit,
because only finitely many polynomial coefficients occur. -/
theorem weak_label {L : ℕ → R} {l : R} (h : ∀ f, Tendsto (fun n => B f (L n)) atTop (𝓝 (B f l)))
    (p : P) (T : P →ₗ[ℂ] Space) :
    Tendsto (fun n => T (d (L n) p)) atTop (𝓝 (T (d l p))) := by
  induction p using polys_induction generalizing T with
  | constant z => simp only [d_lit]; exact tendsto_const_nhds
  | add p q ih ik =>
    simp only [map_add]
    exact (ih T).add (ik T)
  | step f p ih =>
    simp only [d_step,map_add,map_smul]
    exact ((h f).smul_const (T p)).add (ih (T.comp (LinearMap.mulLeft ℂ (field f))))

theorem high_down (p : P) (g : R) :
    Tendsto (fun n => embed (d (HJ.mode n * g) p)) atTop (𝓝 0) := by
  have b (f : R) : Tendsto (fun n => B f (HJ.mode n * g)) atTop (𝓝 (B f 0)) := by
    simp only [B,mul_comm (HJ.mode _) g,←mul_assoc,mul_zero,map_zero]
    simpa only [Complex.ofReal_zero] using cast_tendsto (weak_mode (f*g))
  have z : d 0 p = 0 := by
    induction p using polys_induction with
    | constant a => exact d_lit _ _
    | add p q ih ik => rw [map_add,ih,ik,zero_add]
    | step f q ih => rw [d_step,B_zero,zero_smul,ih,mul_zero,zero_add]
  simpa only [z,map_zero] using weak_label b p embed

theorem high_square_down (p : P) (g : R) :
    Tendsto (fun n => embed (d (HJ.mode n * (HJ.mode n * g)) p)) atTop
      (𝓝 ((1/2 : ℂ) • embed (d g p))) := by
  have b (f : R) : Tendsto (fun n => B f (HJ.mode n * (HJ.mode n * g))) atTop
      (𝓝 (B f ((1/2 : ℝ) • g))) := by
    have e (n : ℕ) : f * (HJ.mode n * (HJ.mode n * g)) = f*g*(HJ.mode n*HJ.mode n) := by ring
    rw [B_smul]
    simp only [B,e]
    simpa only [Complex.ofReal_mul] using cast_tendsto (weak_square (f*g))
  have z : d ((1/2 : ℝ) • g) p = (1/2 : ℂ) • d g p := by
    induction p using polys_induction with
    | constant a => rw [d_lit,d_lit,smul_zero]
    | add p q ih ik => rw [map_add,map_add,ih,ik,smul_add]
    | step f q ih =>
      rw [d_step,B_smul,ih,d_step,smul_add,smul_smul,mul_smul_comm]
      simp
  simpa only [z,map_smul] using weak_label b p embed

theorem high_bounded (p : P) : ∃ C : ℝ, 0 < C ∧
    ∀ n, ‖embed (number (HJ.mode n) p)‖ ≤ C := by
  have e := Labels.same HJ.mode (b := 1) (fun n x => by
    rw [HJ.mode_eval]; exact Real.abs_sin_le_one _)
  have a := (Tracks.constant p).apply_number e
  obtain ⟨B,hb,b⟩ := (a.pairing a).bound
  refine ⟨B+1,by positivity,fun n => ?_⟩
  have z : ‖embed (number (HJ.mode n) p)‖ ^ 2 ≤ B := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),embed_inner]
    exact (Complex.re_le_norm _).trans (b n)
  nlinarith [sq_nonneg (‖embed (number (HJ.mode n) p)‖ - 1)]

theorem mixed_zero (p q : P) (f : R) :
    Tendsto (fun n => form (number (HJ.mode n) p) (d (HJ.mode n * f) q)) atTop (𝓝 0) := by
  obtain ⟨C,_,b⟩ := high_bounded p
  have a := (high_down q f).norm.const_mul C
  rw [norm_zero,mul_zero] at a
  refine squeeze_zero_norm (fun n => ?_) a
  rw [←embed_inner]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b n) (norm_nonneg _))

#print axioms weak_label
#print axioms high_down
#print axioms high_square_down
#print axioms high_bounded
#print axioms mixed_zero
end ADM.Quantum.HalfFock.Oscillator.Approx
