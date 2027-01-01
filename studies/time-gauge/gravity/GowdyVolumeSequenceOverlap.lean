import GowdyVolumeSequencePredict

/-! # The interference of two clock histories tends to the probability of their intersection -/
noncomputable section
namespace ADM.Gowdy.VolumeSequence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History VolumeProp VolumeFlow VolumeChannel VolumeCrossing
open Set MeasureTheory ArealWindow
open ArealFourier (tensor tensor_sub tensor_norm)
open scoped InnerProductSpace ENNReal
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
variable {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s : ℕ → ℝ} {d : ℝ → ℝ}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem project_symm (T : Model F) (e : Test) (x y : Kin F) :
    ⟪project T e x,y⟫_ℂ = ⟪x,project T e y⟫_ℂ := by
  rw [← (slice T e.b).inner_map_map,← (slice T e.b).inner_map_map x (project T e y),
    project,project,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,
    event_inner]

theorem run_symm (T : Model F) (l : List Test) (x y : Kin F) :
    ⟪run T l x,y⟫_ℂ = ⟪x,run T l.reverse y⟫_ℂ := by
  induction l generalizing x y with
  | nil => rfl
  | cons e es ih =>
    rw [run,ih,project_symm,List.reverse_cons,run_append]
    rfl

theorem intersect (d : ℝ → ℝ) (l r : List Test) :
    accept d (r ++ l.reverse) = accept d l ∩ accept d r := by
  ext q
  simp only [mem_inter_iff,accept_iff,List.forall_mem_append,List.mem_reverse,and_comm]

omit [CompleteSpace F] in
theorem encode_inner (s : ℝ) {w : F} (hw : ‖w‖ = 1) (g f : Weyl.H) :
    ⟪encode s w g,encode s w f⟫_ℂ = ⟪g,f⟫_ℂ := by
  rw [encode,encode,LinearIsometryEquiv.inner_map_map,ArealFourier.tensor_inner,
    LinearIsometryEquiv.inner_map_map,inner_self_eq_norm_sq_to_K,hw]
  simp

theorem Matches.coefficient (h : Matches A v s d) (hv : ∀ n, ‖v n‖ = 1)
    (es : List Test) (g : Weyl.H) :
    Tendsto (fun n => ⟪encode (s n) (v n) g,
      run (A n) es (encode (s n) (v n) g)⟫_ℂ) atTop
      (𝓝 ((law g (accept d es)).toReal : ℂ)) := by
  have hz := (h.sequence es g).const_mul ‖g‖
  rw [mul_zero] at hz
  have he : ((law g (accept d es)).toReal : ℂ) =
      ⟪g,event (accepted d es) g⟫_ℂ := by
    rw [law_apply (accepted d es),ENNReal.toReal_ofReal (sq_nonneg _),
        Complex.ofReal_pow]
    refine Eq.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (event (accepted d es) g)).symm ?_
    rw [event_inner,event_idem]
  rw [he]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hz.eventually_lt_const hε] with n hn
  rw [dist_eq_norm,← encode_inner (s n) (hv n) g,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans_lt (by rwa [encode_norm,hv,mul_one])

theorem Matches.overlap (h : Matches A v s d) (hv : ∀ n, ‖v n‖ = 1)
    (l r : List Test) (g : Weyl.H) :
    Tendsto (fun n => ⟪run (A n) l (encode (s n) (v n) g),
      run (A n) r (encode (s n) (v n) g)⟫_ℂ) atTop
      (𝓝 ((law g (accept d l ∩ accept d r)).toReal : ℂ)) := by
  have hu := h.coefficient hv (r ++ l.reverse) g
  rw [intersect] at hu
  simp only [run_append] at hu
  simp only [run_symm (l := l)]
  exact hu

#print axioms project_symm
#print axioms run_symm
#print axioms intersect
#print axioms encode_inner
#print axioms Matches.coefficient
#print axioms Matches.overlap

end ADM.Gowdy.VolumeSequence
