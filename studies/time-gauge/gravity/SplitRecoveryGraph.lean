import SplitRecoveryMoments

/-! # A sharp lower bound for any sequence in the cutoff adjoint graphs -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 700000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {x y : ℕ → H} {v : H}

theorem Graph.paired (hg : Graph J A x y) (h : Moments A V) (hJ : Realizes J)
    (hx : Tendsto x atTop (𝓝 v)) (u : Poly β κ) :
    Tendsto (fun j => ⟪J (A j u), y j⟫_ℂ) atTop (𝓝 ((V:ℂ) * ⟪J u,v⟫_ℂ)) := by
  refine (h.moving_square hJ hx u).congr' ?_
  filter_upwards with j
  rw [hg j,Module.End.mul_apply]

theorem Graph.lower (hg : Graph J A x y) (h : Moments A V) (hJ : Realizes J)
    (hx : Tendsto x atTop (𝓝 v)) {r : ℝ} (hr : r < Real.sqrt V * ‖v‖) :
    ∀ᶠ j in atTop, r < ‖y j‖ := by
  by_cases hn : r < 0
  · exact Eventually.of_forall fun j => hn.trans_le (norm_nonneg _)
  obtain ⟨u,hu⟩ := witness hJ.dense h.positive (not_lt.mp hn) hr
  filter_upwards [((h.first_norm hJ u).mul_const r).eventually_lt
    (hg.paired h hJ hx u).norm hu] with j hj
  by_contra! hle
  exact (not_le.mpr hj) ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hle (norm_nonneg _)))

/-- Every fixed polynomial attains the bound in the limit. -/
theorem Moments.attained (h : Moments A V) (hJ : Realizes J) (u : Poly β κ) :
    Graph J A (fun _ => J u) (fun j => J (A j u)) ∧
    Tendsto (fun j => ‖J (A j u)‖) atTop (𝓝 (Real.sqrt V * ‖J u‖)) :=
  ⟨hJ.polynomial_graph h.symmetric (fun _ => u),h.first_norm hJ u⟩

private theorem distance_bound (a b v y : H) (z : ℂ) :
    ‖⟪b,v⟫_ℂ * ⟪a,y⟫_ℂ - ⟪a,v⟫_ℂ * ⟪b,y⟫_ℂ‖ ≤
      (‖⟪b,v⟫_ℂ‖ * ‖a‖ + ‖⟪a,v⟫_ℂ‖ * ‖b‖) * ‖y - z • v‖ := by
  have he : ⟪b,v⟫_ℂ * ⟪a,y⟫_ℂ - ⟪a,v⟫_ℂ * ⟪b,y⟫_ℂ =
      ⟪b,v⟫_ℂ * ⟪a,y - z • v⟫_ℂ - ⟪a,v⟫_ℂ * ⟪b,y - z • v⟫_ℂ := by
    rw [inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right]
    ring
  rw [he,add_mul,mul_assoc,mul_assoc]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _))

/-- With vanishing first moments the lower bound survives both a strongly converging
correction in output space and all scalar shifts, simultaneously at each cutoff. -/
theorem Graph.uniform (hg : Graph J A x y) (h : Moments A V) (hJ : Realizes J)
    (h₁ : Centered A) (hx : Tendsto x atTop (𝓝 v))
    {b : ℕ → H} {w : H} (hb : Tendsto b atTop (𝓝 w))
    {r : ℝ} (hr : r < Real.sqrt V * ‖v‖) :
    ∀ᶠ j in atTop, ∀ z : ℂ, r < ‖y j - b j - z • x j‖ := by
  by_cases hn : r < 0
  · exact Eventually.of_forall fun _ _ => hn.trans_le (norm_nonneg _)
  obtain ⟨u,hu⟩ := witness hJ.dense h.positive (not_lt.mp hn) hr
  have hp : 0 < ‖⟪J u,v⟫_ℂ‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [he,mul_zero,norm_zero] at hu
    exact not_lt.mpr (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (not_lt.mp hn)) hu
  have ht := mul_lt_mul_of_pos_left hu hp
  have hp' := (tendsto_const_nhds (x:=J u)).inner (𝕜:=ℂ) hx
  have hq := h.moving_first hJ h₁ hx u
  have hd : Tendsto (fun j => ⟪J u, y j - b j⟫_ℂ) atTop (𝓝 (0 - ⟪J u,w⟫_ℂ)) := by
    refine (hq.sub ((tendsto_const_nhds (x:=J u)).inner (𝕜:=ℂ) hb)).congr' ?_
    filter_upwards with j
    rw [inner_sub_right,hg j]
  have he : Tendsto (fun j => ⟪J (A j u),y j - b j⟫_ℂ) atTop
      (𝓝 ((V:ℂ) * ⟪J u,v⟫_ℂ - 0)) := by
    refine ((hg.paired h hJ hx u).sub (h.moving_first hJ h₁ hb u)).congr' ?_
    filter_upwards with j
    rw [inner_sub_right]
  have lhs := ((hp'.norm.mul (h.first_norm hJ u)).add (hq.norm.mul_const ‖J u‖)).mul_const r
  have rhs := ((hp'.mul he).sub (hq.mul hd)).norm
  have strict := lhs.eventually_lt rhs (by
    rw [norm_zero,zero_mul,add_zero,sub_zero,zero_mul,sub_zero,norm_mul,mul_assoc]
    exact ht)
  filter_upwards [strict] with j hj z
  by_contra! hle
  exact (not_le.mpr hj) ((distance_bound (J (A j u)) (J u) (x j) (y j - b j) z).trans
    (mul_le_mul_of_nonneg_left hle (by positivity)))

#print axioms Graph.paired
#print axioms Graph.lower
#print axioms Moments.attained
#print axioms Graph.uniform
end ADM.SplitWick.Recovery
