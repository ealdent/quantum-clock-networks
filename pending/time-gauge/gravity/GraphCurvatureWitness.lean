import GraphCurvature

/-! # Small probes carrying a nonzero response in every large frequency shell -/
noncomputable section
namespace ADM.GraphKinematics.Curvature
open Filter MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

theorem shell {u : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) (hu : Tendsto (Marker.mean u) atTop (𝓝 z)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ r : ℕ in atTop, ∃ n, r ≤ n ∧ n < r+r ∧ ε < ‖u n‖ := by
  have ht : Tendsto (fun r : ℕ => r+r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_add_right r r) tendsto_id
  have hh := ((hu.comp ht).const_mul (2:ℂ)).sub hu
  rw [show (2:ℂ)*z-z=z by ring] at hh
  refine ⟨‖z‖/2,half_pos (norm_pos_iff.mpr hz),?_⟩
  filter_upwards [hh.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hz))),
    eventually_gt_atTop 0] with r hr hp
  have he : (2:ℂ)*Marker.mean u (r+r)-Marker.mean u r =
      (r:ℝ)⁻¹ • ∑ n ∈ Finset.Ico r (r+r), u n := by
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [Marker.mean,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
      Finset.sum_Ico_eq_sub _ (Nat.le_add_right r r),Nat.cast_add]
    rw [←two_mul,mul_sub]
    field_simp
    push_cast
    ring
  change ‖z‖/2 < ‖(2:ℂ)*Marker.mean u (r+r)-Marker.mean u r‖ at hr
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (r:ℝ)⁻¹),
    lt_inv_mul_iff₀ (by positivity : 0 < (r:ℝ))] at hr
  by_contra! hc
  apply hr.not_ge
  refine (norm_sum_le _ _).trans ?_
  have h₀ : ∑ n ∈ Finset.Ico r (r+r), ‖u n‖ ≤ ∑ _n ∈ Finset.Ico r (r+r), ‖z‖/2 :=
    Finset.sum_le_sum fun n hn => hc n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2
  simpa using h₀

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {q : Tensor D} {W : s.Potential} {H : s.Operator} {x : Lp ℂ 2 μ}
    {P : Mode.Sector s d} {z a b : Ω → ℕ → ℂ} {m : ℕ}

theorem probe_bound (c : Mode.Carrier P z a b m) (p : D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖s.J (p*c.test n)‖ ≤ Mode.dropTwo n * C := by
  let B := (c.finite p).toLp _
  refine ⟨‖B‖,norm_nonneg _,fun n => ?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [c.value_le p,(c.finite p).coeFn_toLp] with ω hω he
  rw [show B ω = _ from he,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact hω n

theorem response_limit (c : Mode.Carrier P z a b m)
    (hn : ¬∀ᵐ ω ∂μ, Marker.atoms (Marker.mixed (a ω) (b ω)) (z ω) m = 0) :
    ∃ y : Lp ℂ 2 μ, y ≠ 0 ∧
      Tendsto (Mode.average (fun n => d (c.test n))) atTop (𝓝 y) := by
  let u (n : ℕ) := d (c.test n)
  have ht : MemLp (fun ω => c.B ω ^ 2) 2 μ := by simpa using c.finite 1
  have ha := ae_all_iff.mpr (Mode.average_ae u)
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, ‖Mode.average u n ω‖ ≤ c.B ω ^ 2 + c.B ω ^ 2 := by
    filter_upwards [ha,ae_all_iff.mpr c.bound_d] with ω he h
    rw [he]
    exact Marker.mean_bound (by positivity) h n
  have hc : ∀ᵐ ω ∂μ, Tendsto (fun n => Mode.average u n ω) atTop
      (𝓝 (Marker.atoms (Marker.mixed (a ω) (b ω)) (z ω) m)) := by
    filter_upwards [ha,c.limit] with ω he h
    exact h.congr' (Eventually.of_forall fun n => (he n).symm)
  obtain ⟨y,he,hy⟩ := Mode.dominated (ht.add ht) hb hc
  refine ⟨y,?_,hy⟩
  rintro rfl
  apply hn
  filter_upwards [he,Lp.coeFn_zero ℂ 2 μ] with ω h he'
  exact h.symm.trans he'

/-- No adjoint membership assumption. Pair the nonzero derivative limit
with a fixed test and remove the two lower order contributions. -/
theorem pairing_limit (c : Mode.Carrier P z a b m)
    (v : s.Variation q W x d) (h : s.Develops q W H)
    (hn : ¬∀ᵐ ω ∂μ, Marker.atoms (Marker.mixed (a ω) (b ω)) (z ω) m = 0) :
    ∃ p : D, ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (Marker.mean (fun n => ⟪x,H (s.insertion (p*c.test n))⟫_ℂ)) atTop (𝓝 L) := by
  obtain ⟨y,hne,hy⟩ := response_limit c hn
  have hp : ∃ p, ⟪s.J p,y⟫_ℂ ≠ 0 := by
    by_contra! h₀
    apply hne
    apply s.toTests.ext
    intro p
    rw [←inner_conj_symm,h₀,inner_zero_left,map_zero]
  obtain ⟨p,hp⟩ := hp
  refine ⟨star p,_,hp,?_⟩
  have ht : Tendsto (fun n => s.J (c.test n)) atTop (𝓝 0) := by simpa using c.vanishes 1
  have hz : Tendsto (fun n => s.J (star (c.test n))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply Tendsto.congr' _ (show Tendsto (fun n => ‖s.J (c.test n)‖) atTop (𝓝 0)
      from by simpa using ht.norm)
    filter_upwards with n
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ),←inner_self_eq_norm_sq (𝕜:=ℂ),s.pair,s.pair,
      star_star,mul_comm]
  have h₁ := (tendsto_const_nhds (x:=s.J p)).inner (𝕜:=ℂ) hy
  simp only [Mode.average_inner] at h₁
  have h₂ := (hz.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=d (star p)))).add
    ((tendsto_const_nhds (x:=v.y)).inner (c.vanishes (star p)))
  rw [inner_zero_left,inner_zero_right,zero_add] at h₂
  have hh := h₁.add h₂.cesaro_smul
  rw [add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Marker.mean]
  rw [←smul_add,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [v.dual h,v.derivation,star_star,add_assoc]

variable {X C : Type} [TopologicalSpace X] {κ : ℂ} {N M : X → ℂ}

theorem Survey.signal [IsProbabilityMeasure μ] (w : Survey s d C κ N M)
    (ho : ∃ t, N t * M t ≠ 0) :
    ∃ k p m, ¬∀ᵐ ω ∂μ, Marker.atoms
      (Marker.mixed ((w.marks ω).value k p) ((w.marks ω).response κ N M k p))
      ((w.marks ω).phase k) m = 0 := by
  obtain ⟨t,ht⟩ := ho
  by_contra h
  push Not at h
  have hh (k : Axis) (p : Probe) : ∀ᵐ ω ∂μ, ∀ i,
      (w.marks ω).value k p i * (w.marks ω).response κ N M k p i = 0 := by
    filter_upwards [(w.rays k p).modes,ae_all_iff.mpr (h k p)] with ω hm hv
    exact Marker.separated hm.sa hm.sb hm.norm hm.injective hv
  have ha := ae_all_iff.mpr fun k => ae_all_iff.mpr (hh k)
  obtain ⟨ω,hv,he⟩ := (w.visible.and ha).exists
  exact ht ((w.marks ω).separate hv w.coupling w.left w.right he t)

/-- One fixed ray, scalar probe, offset and weight work in every late
shell. The original test range suffices, even for the large response. -/
theorem Survey.witness [IsProbabilityMeasure μ] (w : Survey s d C κ N M)
    (ho : ∃ t, N t * M t ≠ 0) (v : s.Variation q W x d) (h : s.Develops q W H) :
    ∃ k l m p, ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧ ∀ᶠ r : ℕ in atTop,
      ∃ n, r ≤ n ∧ n < r+r ∧
        ‖s.J (p*((w.rays k l).carrier m).test n)‖ ≤ Mode.dropTwo n * B ∧
        ε < ‖⟪x,H (s.insertion (p*((w.rays k l).carrier m).test n))⟫_ℂ‖ := by
  obtain ⟨k,l,m,hn⟩ := w.signal ho
  let c := (w.rays k l).carrier m
  obtain ⟨p,L,hL,hh⟩ := pairing_limit c v h hn
  obtain ⟨B,hB,hb⟩ := probe_bound c p
  obtain ⟨ε,hε,he⟩ := shell hL hh
  refine ⟨k,l,m,p,B,ε,hB,hε,?_⟩
  filter_upwards [he] with r hr
  obtain ⟨n,hl,hu,hv⟩ := hr
  exact ⟨n,hl,hu,hb n,hv⟩

#print axioms Survey.signal
#print axioms Survey.witness
#print axioms shell
#print axioms probe_bound
#print axioms response_limit
#print axioms pairing_limit
end ADM.GraphKinematics.Curvature
