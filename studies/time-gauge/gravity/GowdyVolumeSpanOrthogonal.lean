import GowdyVolumeSpanTrace

/-! # Countable pointwise test for the flux chart

The approach to a prescribed launch uses real continuity at a fixed
log area. One countable family works simultaneously for all log areas.
The orthogonal complement is precisely the kernel of the adjoint factor
in the second component, including when that factor has nonclosed range. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpan
open Filter History MeasureTheory Set VolumeProp VolumeTrace VolumeFlow VolumeCurrent VolumeChart
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {A : Model E} {d : ℕ → E} {y : E} {w : F}

omit [CompleteSpace E] in
private theorem zero_of_dense (hd : DenseRange d) (h : ∀ n, ⟪y,d n⟫_ℂ = 0) : y = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact hd.induction_on (p := fun e => ⟪y,e⟫_ℂ = 0) y
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) h

theorem pair_continuous (G : Factor A F) (b : ℝ) (x z : Kin E) (y : E) (w : F)
    {a c : ℝ → ℝ} (ha : Continuous a) (hc : Continuous c) :
    Continuous (fun t => ⟪y,f A 1 (a t) x b (c t)⟫_ℂ + ⟪w,g G 1 (a t) z b (c t)⟫_ℂ) := by
  have hp (u : Kin E) : Continuous (fun t => (a t,b,c t,u)) :=
    ha.prodMk (continuous_const.prodMk (hc.prodMk continuous_const))
  have hf := (f_joint A 1).comp (hp x)
  have hg := (g_joint G 1).comp (hp z)
  simp only [Function.comp_def] at hf hg
  exact (continuous_const.inner hf).add (continuous_const.inner hg)

theorem at_launch (G : Factor A F) (b : ℝ) (x z : Kin E)
    (h : ∀ a : ℚ, ⟪y,f A 1 (a : ℝ) x b 0⟫_ℂ + ⟪w,g G 1 (a : ℝ) z b 0⟫_ℂ = 0) :
    ⟪y,f A 1 b x b 0⟫_ℂ + ⟪w,g G 1 b z b 0⟫_ℂ = 0 := by
  have hp := pair_continuous G b x z y w continuous_id
    (show Continuous (fun _ : ℝ => (0:ℝ)) from continuous_const)
  exact (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
    (p := fun a => ⟪y,f A 1 a x b 0⟫_ℂ + ⟪w,g G 1 a z b 0⟫_ℂ = 0) b
    (isClosed_eq hp continuous_const) h

theorem orthogonal (G : Factor A F) (b : ℝ) {d : ℕ → E} (hd : DenseRange d)
    {y : E} {w : F} (h : ∀ (a : ℚ) (i : Bool) (n : ℕ),
      ⟪y,f A 1 (a : ℝ) (X i (d n)) b 0⟫_ℂ + ⟪w,g G 1 (a : ℝ) (Z i (d n)) b 0⟫_ℂ = 0) :
    y = 0 ∧ ContinuousLinearMap.adjoint (G.B b) w = 0 := by
  constructor
  · apply zero_of_dense hd
    intro n
    have he := at_launch G b (X true (d n)) (Z true (d n)) (fun a => h a true n)
    rw [f_true,g_true,inner_smul_right,inner_zero_right,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left first_ne
  · apply zero_of_dense hd
    intro n
    have he := at_launch G b (X false (d n)) (Z false (d n)) (fun a => h a false n)
    rw [f_false,g_false,inner_zero_right,zero_add,inner_smul_right] at he
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (mul_eq_zero.mp he).resolve_left second_ne

theorem orthogonal_iff (G : Factor A F) (b : ℝ) (hd : DenseRange d) :
    (∀ (a : ℚ) (i : Bool) (n : ℕ),
      ⟪y,f A 1 (a : ℝ) (X i (d n)) b 0⟫_ℂ + ⟪w,g G 1 (a : ℝ) (Z i (d n)) b 0⟫_ℂ = 0) ↔
      y = 0 ∧ ContinuousLinearMap.adjoint (G.B b) w = 0 := by
  refine ⟨orthogonal G b hd,?_⟩
  rintro ⟨hy,hw⟩ a i n
  rw [hy,inner_zero_left,zero_add,g,← ContinuousLinearMap.adjoint_inner_left,hw,inner_zero_left]

#print axioms pair_continuous
#print axioms at_launch
#print axioms orthogonal
#print axioms orthogonal_iff

end ADM.Gowdy.VolumeSpan
