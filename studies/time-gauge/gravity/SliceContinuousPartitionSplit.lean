import SliceContinuousPartitionBase

/-! # Overlapping subdivisions of an interval without discontinuous projections -/
noncomputable section
namespace ADM.Slice.Partition
open Filter Set
open scoped Topology ContinuousFunctionalCalculus
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {A : E →L[ℂ] E} {K : E →L[ℂ] H} {a b d t q C ε : ℝ} {f : ℝ → ℝ}

local instance : CStarAlgebra (E →L[ℂ] E) where

private theorem ramp {u v : ℝ} (huv : u < v) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ s, 0 ≤ r s ∧ r s ≤ 1) ∧
      (∀ s, s ≤ u → r s = 0) ∧ ∀ s, v ≤ s → r s = 1 := by
  refine ⟨fun s => max 0 (min 1 ((s-u)/(v-u))), by fun_prop,?_,?_,?_⟩
  · exact fun s => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  · intro s hs
    exact max_eq_left <| (min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr huv.le))
  · intro s hs
    have he := (one_le_div (sub_pos.mpr huv)).mpr (sub_le_sub hs (le_refl u))
    simp only [min_eq_left he,max_eq_right zero_le_one]

private theorem split_norm {r : ℝ → ℝ} (hf : Continuous f) (hr : Continuous r)
    (hb : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (A : E →L[ℂ] E) (x : E) :
    let p := cfc (fun s => (1-r s)*f s) A x
    let m := cfc (fun s => r s*f s) A x
    p + m = cfc f A x ∧ ‖p‖^2 + ‖m‖^2 ≤ ‖cfc f A x‖^2 := by
  let g (s : ℝ) := (1-r s)*f s
  let h (s : ℝ) := r s*f s
  let k (s : ℝ) := 1-2*r s
  have hg : Continuous g := (continuous_const.sub hr).mul hf
  have hh : Continuous h := hr.mul hf
  have hk : Continuous k := continuous_const.sub (continuous_const.mul hr)
  have he : cfc g A + cfc h A = cfc f A := by
    rw [← cfc_add A g h hg.continuousOn hh.continuousOn]
    apply cfc_congr
    intro s _
    change (1-r s)*f s + r s*f s = f s
    ring
  have hd : cfc g A - cfc h A = cfc k A * cfc f A := by
    rw [← cfc_sub g h A hg.continuousOn hh.continuousOn,
      ← cfc_mul k f A hk.continuousOn hf.continuousOn]
    apply cfc_congr
    intro s _
    change (1-r s)*f s - r s*f s = (1-2*r s) * f s
    ring
  have hn : ‖cfc k A‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro s _
    obtain ⟨h₁,h₂⟩ := hb s
    change ‖1-2*r s‖ ≤ 1
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [h₁,h₂]
  have hu : cfc g A x + cfc h A x = cfc f A x := by
    rw [← ContinuousLinearMap.add_apply,he]
  have hv : ‖cfc g A x - cfc h A x‖ ≤ ‖cfc f A x‖ := by
    rw [← ContinuousLinearMap.sub_apply,hd,ContinuousLinearMap.mul_apply]
    exact ((cfc k A).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  refine ⟨hu,?_⟩
  change ‖cfc g A x‖^2 + ‖cfc h A x‖^2 ≤ ‖cfc f A x‖^2
  have ht := parallelogram_law_with_norm ℂ (cfc g A x) (cfc h A x)
  rw [hu] at ht
  nlinarith only [ht,pow_le_pow_left₀ (norm_nonneg _) hv 2]

/-- Split one continuous spectral multiplier into two, each localized
in an interval of relative width q. The resulting vectors sum exactly,
with total squared norm no larger than that of the original vector. -/
theorem Local.split (hs : Local A f a d) (hf : Continuous f)
    (hd : 0 ≤ d) (hq : 1/2 < q) :
    ∃ g h : ℝ → ℝ, Continuous g ∧ Continuous h ∧
      Local A g a (q*d) ∧ Local A h (a+d-q*d) (q*d) ∧
      ∀ x : E, cfc g A x + cfc h A x = cfc f A x ∧
        ‖cfc g A x‖^2 + ‖cfc h A x‖^2 ≤ ‖cfc f A x‖^2 := by
  rcases hd.eq_or_lt with he | hdp
  · subst d
    refine ⟨f,fun _ => 0,hf,continuous_const,by simpa using hs,?_,?_⟩
    · exact fun _ _ h => (h rfl).elim
    · intro x
      simp [cfc_const_zero]
  have hlt : a+d-q*d < a+q*d := by nlinarith only [hq,hdp]
  obtain ⟨r,hr,hb,hl,hu⟩ := ramp hlt
  refine ⟨fun s => (1-r s)*f s,fun s => r s*f s,
    (continuous_const.sub hr).mul hf,hr.mul hf,?_,?_,split_norm hf hr hb A⟩
  · intro s ht hn
    have hm := hs s ht (right_ne_zero_of_mul hn)
    refine ⟨hm.1,le_of_not_gt fun e => hn ?_⟩
    simp [hu s e.le]
  · intro s ht hn
    have hm := hs s ht (right_ne_zero_of_mul hn)
    refine ⟨le_of_not_gt fun e => hn ?_,by rw [sub_add_cancel]; exact hm.2⟩
    simp [hl s e.le]

#print axioms Local.split
end ADM.Slice.Partition
