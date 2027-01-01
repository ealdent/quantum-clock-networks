import GowdyVolumeBranchTest

/-! # Overlaps of finite histories with two radiation inputs

Each history has a scalar accepted packet. Their inner product times
the incoming radiation overlap is the asymptotic mixed coefficient.
A single separating test therefore forces radiation orthogonality. -/
noncomputable section
namespace ADM.Gowdy.VolumeBranch
open Filter History VolumeProp VolumeSequence ArealWindow
open Set MeasureTheory
open VolumeRotor (unitVector unitVector_norm)
open scoped InnerProductSpace ENNReal Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

section Fixed
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem encode_mixed (s : ℝ) (v w : F) (g f : Weyl.H) :
    ⟪encode s v g,encode s w f⟫_ℂ = ⟪g,f⟫_ℂ * ⟪v,w⟫_ℂ := by
  rw [encode,encode,LinearIsometryEquiv.inner_map_map,ArealFourier.tensor_inner,
    LinearIsometryEquiv.inner_map_map]

theorem run_norm (T : Model F) (l : List Test) (x : Kin F) :
    ‖run T l x‖ ≤ ‖x‖ := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons i l hi => exact (hi _).trans (project_le T i x)

omit [CompleteSpace F] in
private theorem mixed_error (x y u z : F) :
    ‖⟪x,y⟫_ℂ - ⟪u,z⟫_ℂ‖ ≤ ‖x-u‖ * ‖y‖ + ‖u‖ * ‖y-z‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪u,y⟫_ℂ _).trans ?_
  rw [← inner_sub_left,← inner_sub_right]
  exact add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)

end Fixed

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
variable {A : ∀ n, Model (E n)} {v w : ∀ n, E n} {s : ℕ → ℝ} {d e : ℝ → ℝ}

theorem mixed (hd : Matches A v s d) (he : Matches A w s e)
    (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (l r : List Test) (g f : Weyl.H) :
    Tendsto (fun n => ⟪run (A n) l (encode (s n) (v n) g),
      run (A n) r (encode (s n) (w n) f)⟫_ℂ -
      ⟪event (accepted d l) g,event (accepted e r) f⟫_ℂ * ⟪v n,w n⟫_ℂ) atTop (𝓝 0) := by
  have ht := ((hd.sequence l g).mul_const ‖f‖).add
    ((he.sequence r f).const_mul ‖event (accepted d l) g‖)
  rw [zero_mul,mul_zero,zero_add] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_lt_const hε] with n hn
  rw [dist_eq_norm,sub_zero,← encode_mixed (s n)]
  refine lt_of_le_of_lt ((mixed_error _ _ _ _).trans ?_) hn
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  · refine (run_norm _ _ _).trans_eq ?_
    rw [encode_norm,hw,mul_one]
  · rw [encode_norm,hv,mul_one]

theorem cross (hd : Matches A v s d) (he : Matches A w s e)
    (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (ho : Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0))
    (l r : List Test) (g f : Weyl.H) :
    Tendsto (fun n => ⟪run (A n) l (encode (s n) (v n) g),
      run (A n) r (encode (s n) (w n) f)⟫_ℂ) atTop (𝓝 0) := by
  have ht := (mixed hd he hv hw l r g f).add
    (ho.const_mul ⟪event (accepted d l) g,event (accepted e r) f⟫_ℂ)
  simpa only [sub_add_cancel,mul_zero,zero_add] using ht

theorem separated (hne : d ≠ e) :
    ∃ (g : Weyl.H) (i : Test), ‖g‖ = 1 ∧
      event (measurable d i) g = 0 ∧ event (measurable e i) g = g := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
  rcases lt_or_gt_of_ne ht with h|h
  · obtain ⟨g,hg,h₀,h₁⟩ := distinguishing h 0
    exact ⟨g,above t 0,hg,h₀,h₁⟩
  obtain ⟨g,hg,h₀,h₁⟩ := distinguishing h 0
  refine ⟨g,(above t 0).neg,hg,?_,?_⟩
  · change event (measurable d (above t 0)).compl g = 0
    rw [event_neg (measurable d (above t 0)),h₁,sub_self]
  · change event (measurable e (above t 0)).compl g = g
    rw [event_neg (measurable e (above t 0)),h₀,sub_zero]

theorem orthogonal (hd : Matches A v s d) (he : Matches A w s e)
    (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1) (hne : d ≠ e) :
    Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨g,i,hg,h₀,h₁⟩ := separated hne
  have hleft := mixed hd he hv hw [i] [] g g
  have hright := mixed hd he hv hw [] [i] g g
  simp only [run,accept,univ_inter,event_univ,h₀,project_symm,
    inner_zero_left,zero_mul,sub_zero] at hleft
  simp only [run,accept,univ_inter,event_univ,h₁,
    inner_self_eq_norm_sq_to_K,hg] at hright
  simpa using hleft.sub hright

#print axioms encode_mixed
#print axioms run_norm
#print axioms mixed
#print axioms cross
#print axioms separated
#print axioms orthogonal
end ADM.Gowdy.VolumeBranch
