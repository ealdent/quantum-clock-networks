import TorusTomographyCover

/-! # Uniform stability against bounded perturbations of a clock Hamiltonian -/
noncomputable section
namespace ADM.Quantum.TorusTomography
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open TorusRead (read)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

variable {D : Submodule ℂ E} (A B : Path E) (κ s : ℝ)
    {l h t M ε : ℝ}

private theorem two_amplitudes (u v w y : ℂ) (hu : ‖u‖ ≤ 1) (hy : ‖y‖ ≤ M) :
    |2 * ⟪u,v⟫_ℝ - 2 * ⟪w,y⟫_ℝ| ≤ 2 * (‖v-y‖ + ‖u-w‖ * M) := by
  have e : ⟪u,v⟫_ℝ - ⟪w,y⟫_ℝ = ⟪u,v-y⟫_ℝ + ⟪u-w,y⟫_ℝ := by
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [← mul_sub,e,abs_mul,abs_of_pos zero_lt_two]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) zero_lt_two.le
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

omit [CompleteSpace E] in
private theorem amp_bound (w : Probe D) (T : E →L[ℂ] E) :
    ‖⟪w.p,T w.x⟫_ℂ‖ ≤ ‖T‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [w.p_unit,one_mul]
  simpa only [w.x_unit,mul_one] using T.le_opNorm w.x

private theorem deriv_error (w : Probe D) (hM : ‖A.generator κ t‖ ≤ M) :
    |deriv (read B κ s w.p w.x) t - deriv (read A κ s w.p w.x) t| ≤
      2 * (‖deriv (B.U κ s) t - deriv (A.U κ s) t‖ + ‖B.U κ s t - A.U κ s t‖ * M) := by
  rw [(TorusRead.read_derivative _ _ _ _ _ _).deriv,
    (TorusRead.read_derivative _ _ _ _ _ _).deriv]
  have hm := (norm_nonneg _).trans hM
  have hu := (amp_bound w _).trans (B.U_norm_le κ s t)
  have hv : ‖⟪w.p,deriv (A.U κ s) t w.x⟫_ℂ‖ ≤ M := by
    rw [A.derivative]
    exact (amp_bound w _).trans ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (A.U_norm_le κ s t)).trans hM))
  refine (two_amplitudes _ _ _ _ hu hv).trans ?_
  rw [← inner_sub_right,← inner_sub_right,← ContinuousLinearMap.sub_apply,
    ← ContinuousLinearMap.sub_apply]
  exact mul_le_mul_of_nonneg_left (add_le_add (amp_bound w _)
    (mul_le_mul_of_nonneg_right (amp_bound w _) hm)) zero_lt_two.le

/-- M bounds the generator including the rate. -/
def loss (κ l h M : ℝ) := 2 * |κ| * (1 + 2 * M * (h-l))

theorem probability_error (w : Probe D) (hs : s ∈ Icc l h)
    (hM : ∀ r ∈ Icc l h, ‖A.generator κ r‖ ≤ M)
    (he : ∀ r ∈ Icc l h, ‖B.H r - A.H r‖ ≤ ε)
    {r t : ℝ} (hr : r ∈ Icc l h) (ht : t ∈ Icc l h) :
    |(read B κ s w.p w.x r - read B κ s w.p w.x t) -
      (read A κ s w.p w.x r - read A κ s w.p w.x t)| ≤ loss κ l h M * ε * |r-t| := by
  let f := fun y => read B κ s w.p w.x y - read A κ s w.p w.x y
  have hd (y : ℝ) : HasDerivAt f
      (deriv (read B κ s w.p w.x) y - deriv (read A κ s w.p w.x) y) y :=
    (TorusRead.read_derivative B κ s y w.p w.x).differentiableAt.hasDerivAt.sub
      (TorusRead.read_derivative A κ s y w.p w.x).differentiableAt.hasDerivAt
  have hC (y : ℝ) (hy : y ∈ Icc l h) : ‖deriv f y‖ ≤ loss κ l h M * ε := by
    rw [Real.norm_eq_abs,(hd y).deriv]
    have hm := (norm_nonneg _).trans (hM y hy)
    have hu := B.interval_comparison A κ s y hs hy he
    refine (deriv_error A B κ s w (hM y hy)).trans ?_
    have hv := B.derivative_comparison A κ s y (he y hy) (hM y hy)
    calc
      _ ≤ 2 * (|κ| * ε + M * (|κ| * ε * (h-l)) + |κ| * ε * (h-l) * M) :=
        mul_le_mul_of_nonneg_left (add_le_add (hv.trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hm)))
          (mul_le_mul_of_nonneg_right hu hm)) zero_lt_two.le
      _ = _ := by unfold loss; ring
  have hb := (convex_Icc l h).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt) hC ht hr
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hb
  rw [sub_sub_sub_comm]
  exact hb

variable {A κ s} {P : Finset (Probe D)} {δ : ℝ}

theorem Resolves.perturb (hP : Resolves A κ s (Icc l h) P δ) (hs : s ∈ Icc l h)
    (hM : ∀ r ∈ Icc l h, ‖A.generator κ r‖ ≤ M)
    (he : ∀ r ∈ Icc l h, ‖B.H r - A.H r‖ ≤ ε) :
    Resolves B κ s (Icc l h) P (δ - loss κ l h M * ε) := by
  intro r hr t ht
  obtain ⟨w,hw,h⟩ := hP r hr t ht
  refine ⟨w,hw,?_⟩
  have e := probability_error A B κ s w hs hM he hr ht
  have g := abs_sub_abs_le_abs_sub
    (read A κ s w.p w.x r - read A κ s w.p w.x t)
    (read B κ s w.p w.x r - read B κ s w.p w.x t)
  rw [abs_sub_comm] at e
  rw [sub_mul]
  linarith

theorem Resolves.stable (hP : Resolves A κ s (Icc l h) P δ) (hs : s ∈ Icc l h)
    (hd : 0 < δ) :
    ∃ η > 0, ∀ B : Path E, (∀ r ∈ Icc l h, ‖B.H r - A.H r‖ ≤ η) →
      Resolves B κ s (Icc l h) P (δ/2) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f:=A.generator κ) (s:=Icc l h) (A.generator_continuous κ).continuousOn
  let η := (δ/2)/(|loss κ l h M| + 1)
  have he : 0 < η := by unfold η; positivity
  have hl : loss κ l h M * η ≤ δ/2 := by
    calc
      _ ≤ (|loss κ l h M| + 1) * η := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) he.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  refine ⟨η,he,?_⟩
  intro B hb r hr t ht
  obtain ⟨w,hw,he'⟩ := hP.perturb B hs hM hb r hr t ht
  exact ⟨w,hw,(mul_le_mul_of_nonneg_right (by linarith : δ/2 ≤ δ-loss κ l h M*η)
    (abs_nonneg _)).trans he'⟩

theorem Resolves.cutoffs (hP : Resolves A κ s (Icc l h) P δ) (hs : s ∈ Icc l h)
    (hd : 0 < δ) {α : Type} {L : Filter α} (F : α → Path E)
    (hF : ∀ ε > 0, ∀ᶠ j in L, ∀ r ∈ Icc l h, ‖(F j).H r - A.H r‖ < ε) :
    ∀ᶠ j in L, Resolves (F j) κ s (Icc l h) P (δ/2) := by
  obtain ⟨η,hη,h⟩ := hP.stable hs hd
  filter_upwards [hF η hη] with j hj
  exact h (F j) (fun r hr => (hj r hr).le)

#print axioms Resolves.stable
#print axioms Resolves.cutoffs
#print axioms probability_error
#print axioms Resolves.perturb

end ADM.Quantum.TorusTomography
