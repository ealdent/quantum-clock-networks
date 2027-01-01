import SliceWeylBarePrice

/-! # Testing against arbitrary states of bounded mean occupation -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bare
open Set Filter ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.LatticeCharge (Site)
open ADM.Quantum.Osgood (siteFreq siteFreq_pos clockU atPlanck)
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.Osgood.Pair.Sample (Hilbert)
open ADM.Quantum.Osgood.Pair.Escape (few bounded project project_le project_apply
  project_inner project_idem project_mono mass_sum source source_mass sparse_test)
open ADM.Quantum.AntiWick.Infinite (AllMode AllOcc)
open ADM.Quantum.AntiWick.Infinite.Occupation (ParticleCap ModeBound TotalBound)
open scoped Topology InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
variable {x y : Hilbert} {s c a h t δ ε B M b r : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {n N L R : ℕ} {i : Site} {S : Finset Site}

open ADM.Quantum.AntiWick.Infinite (End)
open ADM.Quantum.Osgood.Pair.Sample (ev)

/-- A pair cannot be lowered from a site with no quanta in either mode. -/
theorem down_cost_le (i : Site) (n : ℕ) (hx : ‖x‖ = 1) :
    ‖down i n x‖^2 ≤ ‖unitEntry i x.val 0 0 - 1‖ := by
  have h : down i n * restricted i 0 0 = 0 := by
    simp [down,Finset.sum_mul,restricted_mul]
  have he : project (touched i) x = x - restricted i 0 0 x :=
    Subtype.ext (touched_project i x).symm
  have ha := (down i n).le_of_opNorm_le (down_norm _ _) (project (touched i) x)
  rw [one_mul] at ha
  have he' : down i n (project (touched i) x) = down i n x := by
    rw [he,map_sub,← ContinuousLinearMap.mul_apply,h,ContinuousLinearMap.zero_apply,sub_zero]
  rw [he'] at ha
  rw [defect_eq i hx]
  exact pow_le_pow_left₀ (norm_nonneg _) ha 2

private theorem sum_sq_le (S : Finset Site) (f : Site → Hilbert) :
    ‖∑ i ∈ S, f i‖^2 ≤ (S.card:ℝ) * ∑ i ∈ S, ‖f i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖f i‖)

private theorem adjoint_cost (S : Finset Site) (D : Site → End) (hy : ‖y‖ = 1)
    (hn : ∀ i ∈ S, ‖D i‖ ≤ 1)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Commute (D i) (D j).adjoint)
    (hm : (∑ i ∈ S, ‖D i y‖^2) ≤ M) :
    ‖(∑ i ∈ S, D i).adjoint y‖^2 ≤ (S.card:ℝ) * (M+1) := by
  let W := ∑ i ∈ S, D i
  have h₁ : ev y (W * W.adjoint - W.adjoint * W) ≤ (S.card:ℝ) := by
    rw [show W * W.adjoint - W.adjoint * W = _ from collective_comm S D hc,map_sum]
    refine (Finset.sum_le_sum fun i hi => power_diff (hn i hi) hy).trans_eq ?_
    simp
  have h₂ : ‖W y‖^2 ≤ S.card * M := by
    unfold W
    rw [ContinuousLinearMap.sum_apply]
    exact (sum_sq_le _ _).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [← diff_sq W y 0,map_zero,zero_smul,sub_zero,sub_zero] at h₁
  change ‖W.adjoint y‖^2 ≤ _
  linarith only [h₁,h₂]

private theorem inner_cost (S : Finset Site) (D : Site → End) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hn : ∀ i ∈ S, ‖D i‖ ≤ 1)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Commute (D i) (D j).adjoint)
    (hm : (∑ i ∈ S, ‖D i y‖^2) ≤ M)
    (hb : (∑ i ∈ S, ‖D i x - (b:ℂ) • x‖^2) ≤ B) :
    (S.card:ℝ) * (b * ‖⟪y,x⟫_ℂ‖)^2 ≤ 2*(B+M+1) := by
  by_cases hs : S.card = 0
  · have hM : 0 ≤ M := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hm
    have hB : 0 ≤ B := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hb
    rw [hs,Nat.cast_zero,zero_mul]; positivity
  let W := ∑ i ∈ S, D i
  let q := ((S.card:ℂ) * (b:ℂ)) • x
  have h₁ : ‖W x - q‖^2 ≤ (S.card:ℝ) * B := by
    have h := (sum_sq_le S (fun i => D i x - (b:ℂ) • x)).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
      ← ContinuousLinearMap.sum_apply] at h
    exact h
  have h₂ := adjoint_cost S D hy hn hc hm
  have h₃ : ‖⟪y,q⟫_ℂ‖ ≤ ‖W x - q‖ + ‖W.adjoint y‖ := by
    refine (norm_le_norm_sub_add _ ⟪y,W x⟫_ℂ).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev,← inner_sub_right]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hy,one_mul])
    · rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hx,mul_one])
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₃ 2
  unfold q at h₄
  rw [inner_smul_right,norm_mul,norm_mul,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs] at h₄
  unfold q at h₁
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < S.card by exact_mod_cast Nat.pos_of_ne_zero hs)).mp
  change ‖W.adjoint y‖^2 ≤ _ at h₂
  have h₅ := sq_nonneg (‖W x - q‖ - ‖W.adjoint y‖)
  unfold q at h₅
  linarith only [h₁,h₂,h₄,h₅]

theorem overlap (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hm : TotalBound y.val M) (hb : 0 < b)
    (hf : ∀ i ∈ cube n, b ≤ ‖v (gain s c i) t‖) :
    (n:ℝ)^15 * (b * ‖⟪y,x⟫_ℂ‖)^2 ≤ 2 * (debt n s c t x + M + 1) := by
  let z (i : Site) := v (gain s c i) t
  let f (i : Site) := (b:ℂ) / z i
  let D (i : Site) := f i • down i n
  have hf' (i : Site) (hi : i ∈ cube n) : ‖f i‖ ≤ 1 := by
    rw [show f i = (b:ℂ) / z i from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hb.le]
    exact (div_le_one (hb.trans_le (hf i hi))).mpr (hf i hi)
  have hc : ((cube n).card:ℝ) = (n:ℝ)^15 := by rw [cube_card,Nat.cast_pow]
  rw [← hc]
  apply inner_cost (cube n) D hx hy
  · intro i hi
    refine (D i).opNorm_le_bound zero_le_one fun u => ?_
    unfold D
    rw [ContinuousLinearMap.smul_apply,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf' i hi)).trans
      ((down i n).le_of_opNorm_le (down_norm i n) u)
  · intro i hi j hj hij
    unfold D
    rw [map_smulₛₗ]
    show _ * _ = _ * _
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul]
    rw [← ContinuousLinearMap.mul_apply,(down_commute hij n n).eq,
      ContinuousLinearMap.mul_apply,smul_comm]
  · refine (Finset.sum_le_sum ?_).trans (defects _ hy hm)
    intro i hi
    rw [show D i = f i • down i n from rfl,ContinuousLinearMap.smul_apply,norm_smul]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hf' i hi)) 2).trans (down_cost_le i n hy)
  · unfold debt
    refine Finset.sum_le_sum ?_
    intro i hi
    have hn : z i ≠ 0 := norm_pos_iff.mp (hb.trans_le (hf i hi))
    have he : D i x - (b:ℂ) • x = f i • (down i n x - z i • x) := by
      rw [smul_sub,smul_smul,show f i * z i = b from div_mul_cancel₀ _ hn]; rfl
    rw [he,norm_smul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hf' i hi)) 2

#print axioms overlap
#print axioms down_cost_le
end ADM.Slice.Tidal.Fock.Bare
