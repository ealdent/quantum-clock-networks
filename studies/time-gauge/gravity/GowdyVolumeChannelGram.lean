import GowdyVolumeChannelLimit

/-! # One row of a pure Gram kernel suffices -/
noncomputable section
namespace ADM.Gowdy.VolumeChannel
open Filter Set VolumeProp
open History VolumeFlow MeasureTheory
open Weyl (phase W)
open ArealFourier (tensor fourier)
open ArealWindow (law event)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


omit [CompleteSpace E] in
theorem gram_bound {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a : ℝ) :
    ‖y - phase a • x‖^2 ≤ 2 * ‖⟪x,y⟫_ℂ - phase a‖ := by
  have he : conj (phase a) * phase a = 1 := by
    rw [show conj (phase a) = phase (-a) from Weyl.phase_star a,
      ← Weyl.phase_add,neg_add_cancel,Weyl.phase_zero]
  have hb := (neg_le_abs _).trans
    (Complex.abs_re_le_norm (conj (phase a) * (⟪x,y⟫_ℂ - phase a)))
  rw [norm_mul,RCLike.norm_conj,Weyl.phase_norm,one_mul,
    mul_sub,he,Complex.sub_re,Complex.one_re] at hb
  rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),inner_smul_left,norm_smul,
    Weyl.phase_norm,hx,hy,RCLike.re_to_complex]
  linarith

section Sequence
variable {D : ℕ → Type} [∀ n, NormedAddCommGroup (D n)]
  [∀ n, InnerProductSpace ℂ (D n)] [∀ n, CompleteSpace (D n)]
variable {A : ∀ n, Model (D n)} {v : ∀ n, D n} {s t d : ℕ → ℝ}

theorem tracks_of_gram_error (hv : ∀ n, ‖v n‖ = 1) (h : ∀ p : ℝ,
    Tendsto (fun n => ‖⟪U (A n) (s n) 0 (t n) (v n),
      U (A n) (s n+p) 0 (t n) (v n)⟫_ℂ - phase (p*d n)‖) atTop (𝓝 0)) :
    Tracks A v s t d := by
  intro p
  have hb := ((h p).const_mul 2).sqrt
  rw [mul_zero,Real.sqrt_zero] at hb
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hb
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
    (Real.sqrt_le_sqrt (gram_bound ((U (A n) (s n) 0 (t n)).norm_map (v n) |>.trans (hv n))
      ((U (A n) (s n+p) 0 (t n)).norm_map (v n) |>.trans (hv n)) _))

theorem tracks_of_gram {c : ℝ} (hv : ∀ n, ‖v n‖ = 1) (h : ∀ p : ℝ,
    Tendsto (fun n => ⟪U (A n) (s n) 0 (t n) (v n),
      U (A n) (s n+p) 0 (t n) (v n)⟫_ℂ) atTop (𝓝 (phase (p*c)))) :
    Tracks A v s t (fun _ => c) := by
  refine tracks_of_gram_error hv (fun p => ?_)
  exact tendsto_iff_norm_sub_tendsto_zero.mp (h p)

end Sequence

#print axioms gram_bound
#print axioms tracks_of_gram_error
#print axioms tracks_of_gram

end ADM.Gowdy.VolumeChannel
