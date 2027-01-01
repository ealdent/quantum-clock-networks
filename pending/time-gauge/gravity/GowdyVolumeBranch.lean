import GowdyVolumeBranchMix

/-! # Normalization of a coherent two-branch preparation

The preparation norm tends to one. From some index on it is nonzero
and ordinary normalization gives an exact unit vector. For an all-index
unit family, use the first packet only at exceptional zero inputs. -/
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

def normalized (s : ℝ) (v w : F) (α β : ℂ) (g f : Weyl.H) : Kin F := by
  classical
  exact if prepare s v w α β g f = 0 then encode s v g
    else unitVector (prepare s v w α β g f)

omit [CompleteSpace F] in
theorem normalized_norm (s : ℝ) {v : F} (w : F) (α β : ℂ) {g : Weyl.H} (f : Weyl.H)
    (hv : ‖v‖ = 1) (hg : ‖g‖ = 1) : ‖normalized s v w α β g f‖ = 1 := by
  unfold normalized
  split
  · rw [encode_norm,hg,hv,mul_one]
  · exact unitVector_norm (by assumption)

theorem run_unitVector (T : Model F) (l : List Test) (x : Kin F) :
    ‖run T l (unitVector x)‖^2 = ‖run T l x‖^2 / ‖x‖^2 := by
  rw [unitVector,run_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),mul_pow,inv_pow,div_eq_inv_mul]

end Fixed

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
variable {A : ∀ n, Model (E n)} {v w : ∀ n, E n} {s : ℕ → ℝ} {d e : ℝ → ℝ}

theorem norm_sq (hd : Matches A v s d) (he : Matches A w s e)
    (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (ho : Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0))
    (α β : ℂ) (g f : Weyl.H) (hg : ‖g‖ = 1) (hf : ‖f‖ = 1)
    (hab : ‖α‖^2 + ‖β‖^2 = 1) :
    Tendsto (fun n => ‖prepare (s n) (v n) (w n) α β g f‖^2) atTop (𝓝 1) := by
  simpa only [run,accept,law_univ,hg,hf,one_pow,ENNReal.ofReal_one,ENNReal.toReal_one,
    mul_one,hab] using probability hd he hv hw ho α β g f []

theorem eventually_ne (hd : Matches A v s d) (he : Matches A w s e)
    (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (ho : Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0))
    (α β : ℂ) (g f : Weyl.H) (hg : ‖g‖ = 1) (hf : ‖f‖ = 1)
    (hab : ‖α‖^2 + ‖β‖^2 = 1) :
    ∀ᶠ n in atTop, prepare (s n) (v n) (w n) α β g f ≠ 0 := by
  filter_upwards [(norm_sq hd he hv hw ho α β g f hg hf hab).eventually
    (lt_mem_nhds zero_lt_one)] with n hn
  intro hz
  rw [hz,norm_zero] at hn
  norm_num at hn

theorem normalized_probability (hd : Matches A v s d) (he : Matches A w s e)
    (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (ho : Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0))
    (α β : ℂ) (g f : Weyl.H) (hg : ‖g‖ = 1) (hf : ‖f‖ = 1)
    (hab : ‖α‖^2 + ‖β‖^2 = 1) (l : List Test) :
    Tendsto (fun n => ‖run (A n) l (unitVector (prepare (s n) (v n) (w n) α β g f))‖^2) atTop
      (𝓝 (‖α‖^2 * (law g (accept d l)).toReal + ‖β‖^2 * (law f (accept e l)).toReal)) := by
  have ht := (probability hd he hv hw ho α β g f l).div
    (norm_sq hd he hv hw ho α β g f hg hf hab) one_ne_zero
  simpa only [run_unitVector,div_one] using ht

theorem unit_probability (hd : Matches A v s d) (he : Matches A w s e)
    (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (ho : Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0))
    (α β : ℂ) (g f : Weyl.H) (hg : ‖g‖ = 1) (hf : ‖f‖ = 1)
    (hab : ‖α‖^2 + ‖β‖^2 = 1) (l : List Test) :
    Tendsto (fun n => ‖run (A n) l (normalized (s n) (v n) (w n) α β g f)‖^2) atTop
      (𝓝 (‖α‖^2 * (law g (accept d l)).toReal + ‖β‖^2 * (law f (accept e l)).toReal)) := by
  refine (normalized_probability hd he hv hw ho α β g f hg hf hab l).congr' ?_
  filter_upwards [eventually_ne hd he hv hw ho α β g f hg hf hab] with n hn
  rw [normalized,if_neg hn]

#print axioms normalized
#print axioms normalized_norm
#print axioms run_unitVector
#print axioms norm_sq
#print axioms eventually_ne
#print axioms normalized_probability
#print axioms unit_probability
end ADM.Gowdy.VolumeBranch
