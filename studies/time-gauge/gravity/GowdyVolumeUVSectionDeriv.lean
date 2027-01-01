import GowdyVolumePropLimit
import GowdyWeylAction

/-! # Strong differentiability of a weighted direct-integral section

The slope representatives are measurable separately at each time.
A single sequence approaching the base time gives the almost-everywhere
bound on their limit. The full punctured filter then gives the strong
derivative, with no common null set required for all times.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVSectionDeriv
open Filter MeasureTheory History Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem dominated_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {X : ι → Kin E} {F : ι → ℝ → E} {g : ℝ → E} {f : Weyl.H} {C : ℝ}
    (hx : ∀ i, ⇑(X i) =ᵐ[volume] F i)
    (ht : ∀ᵐ k : ℝ, Tendsto (fun i => F i k) l (𝓝 (g k)))
    (hb : ∀ᶠ i in l, ∀ᵐ k : ℝ, ‖F i k‖ ≤ C * ‖f k‖) :
    ∃ y : Kin E, ⇑y =ᵐ[volume] g ∧ Tendsto X l (𝓝 y) := by
  have hm : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae l (fun i => ((Lp.memLp _).ae_eq (hx i)).1) ht
  have hg : ∀ᵐ k : ℝ, ‖g k‖ ≤ C * ‖f k‖ := by
    obtain ⟨u,hu⟩ := Filter.exists_seq_tendsto l
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually hb)
    have hv : ∀ᵐ k : ℝ, ∀ n : ℕ, ‖F (u (n+N)) k‖ ≤ C * ‖f k‖ :=
      ae_all_iff.mpr fun n => hN _ (Nat.le_add_left _ _)
    filter_upwards [ht,hv] with k h hk
    exact le_of_tendsto (h.comp (hu.comp (tendsto_add_atTop_nat N))).norm
      (Eventually.of_forall hk)
  have hy := (Lp.memLp f).of_le_mul hm hg
  have hi : Integrable (fun k : ℝ => ‖f k‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
  refine ⟨hy.toLp _,hy.coeFn_toLp,
    VolumeProp.dominated hx hy.coeFn_toLp ht (hi.const_mul ((2*C)^2)) ?_⟩
  filter_upwards [hb] with i hi'
  filter_upwards [hi',hg] with k h₁ h₂
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add h₁ h₂)) 2).trans_eq ?_
  ring

variable {F : ℝ → ℝ → E} {x : ℝ → Kin E} {f : Weyl.H} {a C : ℝ}

private theorem slope_ae (hx : ∀ b : ℝ, ∀ᵐ k : ℝ, x b k = f k • F b k) (a b : ℝ) :
    ⇑(slope x a b) =ᵐ[volume] fun k => f k • slope (fun t => F t k) a b := by
  simp only [slope_def_module]
  filter_upwards [Lp.coeFn_smul (b-a)⁻¹ (x b-x a),Lp.coeFn_sub (x b) (x a),hx b,hx a]
    with k h h' hb ha
  rw [h,Pi.smul_apply,h',Pi.sub_apply,hb,ha,← smul_sub,smul_comm]

private theorem slope_bound
    (hb : ∀ b : ℝ, |b-a| ≤ 1 → ∀ᵐ k : ℝ, f k ≠ 0 → ‖F b k - F a k‖ ≤ C * |b-a|) :
    ∀ᶠ b in 𝓝[≠] a, ∀ᵐ k : ℝ, ‖f k • slope (fun t => F t k) a b‖ ≤ C * ‖f k‖ := by
  have hm : Metric.ball a 1 ∈ 𝓝[≠] a := nhdsWithin_le_nhds (Metric.ball_mem_nhds a zero_lt_one)
  filter_upwards [hm,eventually_mem_nhdsWithin] with b hb' hn
  rw [Metric.mem_ball,Real.dist_eq] at hb'
  filter_upwards [hb b hb'.le] with k hk
  by_cases hf : f k = 0
  · simp [hf]
  rw [norm_smul,mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs,inv_mul_eq_div]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))).mpr (hk hf)

theorem deriv_exists (hx : ∀ b : ℝ, ∀ᵐ k : ℝ, x b k = f k • F b k)
    (hd : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a)
    (hb : ∀ b : ℝ, |b-a| ≤ 1 → ∀ᵐ k : ℝ, f k ≠ 0 → ‖F b k - F a k‖ ≤ C * |b-a|) :
    ∃ y : Kin E, (∀ᵐ k : ℝ, y k = f k • deriv (fun b => F b k) a) ∧ HasDerivAt x y a := by
  simp only [hasDerivAt_iff_tendsto_slope]
  refine dominated_limit (g := fun k => f k • deriv (fun b => F b k) a)
    (slope_ae hx a) ?_ (slope_bound hb)
  filter_upwards [hd] with k hk
  exact tendsto_const_nhds.smul (hasDerivAt_iff_tendsto_slope.mp hk.hasDerivAt)

theorem differentiate (hx : ∀ b : ℝ, ∀ᵐ k : ℝ, x b k = f k • F b k)
    (hd : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a)
    (hb : ∀ b : ℝ, |b-a| ≤ 1 → ∀ᵐ k : ℝ, f k ≠ 0 → ‖F b k - F a k‖ ≤ C * |b-a|) :
    DifferentiableAt ℝ x a := by
  obtain ⟨_,_,hy⟩ := deriv_exists hx hd hb
  exact hy.differentiableAt

theorem identify (hx : ∀ b : ℝ, ∀ᵐ k : ℝ, x b k = f k • F b k)
    (hd : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a)
    (hb : ∀ b : ℝ, |b-a| ≤ 1 → ∀ᵐ k : ℝ, f k ≠ 0 → ‖F b k - F a k‖ ≤ C * |b-a|) :
    ∀ᵐ k : ℝ, deriv x a k = f k • deriv (fun b => F b k) a := by
  obtain ⟨_,he,hy⟩ := deriv_exists hx hd hb
  rwa [hy.deriv]

#print axioms deriv_exists
#print axioms differentiate
#print axioms identify

end ADM.Gowdy.VolumeUVSectionDeriv
