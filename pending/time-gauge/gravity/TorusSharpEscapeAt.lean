import TorusSharpEscapeSpike
import TorusSharpPhysical

/-! # Dense sharp outliers with no increase of wave probabilities -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet
open NormalField (Op)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {h d : ℝ} {x : ↥neutral}

open AntiWick.Infinite (AllOcc momentum)

/-- Every occupation containing at least one wave has probability no
greater in the new state than in the reference state. -/
def WaveLe (y x : ↥neutral) : Prop :=
  ∀ μ : AllOcc, ¬ OnlyShear μ → ‖y.val μ‖ ≤ ‖x.val μ‖

private theorem partial_entry (s : Finset Occ) (μ : Occ) :
    ⟪j (e μ),j (finitePart x s)⟫_ℂ =
      if μ ∈ s then ⟪j (e μ),x⟫_ℂ else 0 := by
  simp only [finitePart,map_sum,map_smul,inner_sum,inner_smul_right,inner_e]
  simp

private theorem probe_entry (μ : Occ) (y : ↥neutral) :
    ⟪j (e μ),y⟫_ℂ = y.val μ.val := by
  rw [j_e]
  exact AntiWick.basis_left _ _

private theorem dominated_spike (s : Finset Occ) (μ : Occ) (hμ : OnlyShear μ.val)
    (d : ℝ) (hu : 1 ≤ ‖j (finitePart x s + (d:ℂ) • e μ)‖) :
    WaveLe (Capped.normalize (j (finitePart x s + (d:ℂ) • e μ))) x := by
  let y := j (finitePart x s + (d:ℂ) • e μ)
  intro ν hν
  by_cases h : momentum ν = 0
  · let i : Occ := ⟨ν,h⟩
    have hi : i ≠ μ := fun e => hν (show OnlyShear i.val from e.symm ▸ hμ)
    have he : ‖⟪j (e i),y⟫_ℂ‖ ≤ ‖⟪j (e i),x⟫_ℂ‖ := by
      unfold y
      rw [map_add,map_smul,inner_add_right,inner_smul_right,inner_e,if_neg hi,mul_zero,
        add_zero,partial_entry]
      split
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    change ‖(Capped.normalize y).val i.val‖ ≤ ‖x.val i.val‖
    rw [← probe_entry,← probe_entry,Capped.normalize,inner_smul_right,norm_mul,
      norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu)).trans he
  · rw [(Capped.normalize y).property ν h,norm_zero]; exact norm_nonneg _

private theorem spike_size (hx : ‖x‖ = 1) (hd : 0 < d) (hd' : d ≤ 1/4)
    (z : D) (hz : ‖j z - x‖ < d^2/2) (μ : Occ) (hn : μ ∉ z.support) :
    let y := j (z + (d:ℂ) • e μ)
    1 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 ∧ ‖y - x‖ ≤ 2*d := by
  let y := j (z + (d:ℂ) • e μ)
  have hdz : ‖y - j z‖ = d := by
    unfold y
    rw [map_add,map_smul,add_sub_cancel_left,norm_smul,j_e_unit,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,mul_one]
  have hdy : ‖y - x‖ ≤ 2*d := by
    have he := dist_triangle y (j z) x
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,hdz] at he
    nlinarith only [he,hz,mul_le_mul_of_nonneg_right hd' hd.le,hd]
  refine ⟨?_,?_,hdy⟩
  · have he : ⟪j z,j (e μ)⟫_ℂ = 0 := by
      rw [← inner_conj_symm,inner_e_j,Finsupp.notMem_support_iff.mp hn,map_zero]
    have ht : ‖y‖^2 = ‖j z‖^2 + d^2 := by
      unfold y
      rw [map_add,map_smul,norm_add_sq (𝕜:=ℂ),inner_smul_right,he,mul_zero,
        map_zero,mul_zero,add_zero,norm_smul,j_e_unit,mul_one,Complex.norm_real,
        Real.norm_eq_abs,sq_abs]
    have hc := norm_sub_norm_le x (j z)
    rw [hx,norm_sub_rev] at hc
    apply (sq_le_sq₀ zero_le_one (norm_nonneg y)).mp
    nlinarith only [ht,hc,hz,sq_nonneg (‖j z‖ - 1)]
  · have he := norm_sub_norm_le y x
    rw [hx] at he
    linarith only [he,hdy,hd']

private theorem after_normalize (A : Op D) (z : D) (u a : ℂ) (M : ℝ)
    (h₁ : 1 ≤ ‖j z‖) (h₂ : ‖j z‖ ≤ 2)
    (hm : 2*|M| < ‖u • j (A z) - a • j z‖) :
    let w := (‖j z‖:ℂ)⁻¹ • z
    M < ‖u • j (A w) - a • j w‖ := by
  dsimp only
  rw [map_smul,map_smul,map_smul,smul_comm u,smul_comm a,← smul_sub,
    norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (le_abs_self _) ((lt_inv_mul_iff₀ (zero_lt_one.trans_le h₁)).mpr ?_)
  exact (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans_lt hm

/-- At every positive scale, in every norm ball about any unit input,
one finite core vector has arbitrarily large errors in all ten physical
directions, even after centering each by an arbitrary complex number. -/
theorem escape_at (ρ : TorusQuantum.Width) (hh : 0 < h) (hx : ‖x‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ w : D, ‖j w‖ = 1 ∧ ‖j w - x‖ ≤ ε ∧ WaveLe (j w) x ∧
      ∀ (i : Fin 5) (a b : ℂ),
      M < ‖(positionScale ρ h : ℂ) • j (Q i w) - a • j w‖ ∧
      M < ‖(positionScale ρ h : ℂ)⁻¹ • j (P h i w) - b • j w‖ := by
  let d := min (ε/4) (1/4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp (finitePart_limit x) (d^2/2)
    (by positivity)).exists
  rw [dist_eq_norm] at hs
  obtain ⟨μ,hμ,hn,hm⟩ := shear_spike (finitePart x s) hh hd (scale_pos ρ hh) (2*|M|)
  let z := finitePart x s + (d:ℂ) • e μ
  obtain ⟨h₁,h₂,h₃⟩ := spike_size hx hd (min_le_right _ _) _ hs μ hn
  have hy : 0 < ‖j z‖ := zero_lt_one.trans_le h₁
  refine ⟨(‖j z‖:ℂ)⁻¹ • z,?_,?_,?_,fun i a b => ?_⟩
  · rw [map_smul]
    exact Capped.normalize_unit hy
  · rw [map_smul]
    refine (Capped.normalize_distance hy hx).trans ?_
    have ht : d ≤ ε/4 := min_le_left _ _
    change ‖j z - x‖ ≤ 2*d at h₃
    linarith only [h₃,ht]
  · rw [map_smul]
    exact dominated_spike s μ hμ d h₁
  · exact ⟨after_normalize (Q i) z _ a M h₁ h₂ (hm i a b).1,
      after_normalize (P h i) z _ b M h₁ h₂ (hm i a b).2⟩

#print axioms escape_at

end ADM.Quantum.Sharp.Free
