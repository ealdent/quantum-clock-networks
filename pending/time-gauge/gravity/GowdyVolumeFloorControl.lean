import GowdyVolumeFloorBase

/-! # Resolution-independent local Lipschitz control of the rate -/

noncomputable section
namespace ADM.Gowdy.VolumeFloor
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

structure Controlled (hbar : ℝ) (g : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ g t
  upper : ∀ t, g t ≤ cost hbar t
  mono : Monotone g
  growth : ∀ {a b : ℝ}, a ≤ b → g b ≤ Real.exp (2*(b-a)) * g a

theorem rate_control (N m : ℕ) [NeZero N] [NeZero m] {δ η : ℝ} (hbar : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) : Controlled hbar (rate N m δ η hbar) :=
  ⟨rate_nonneg _ _ _ _ _,rate_upper _ _ _ _ _ hδ hη,rate_mono _ _ _ _ _,
    fun h => rate_growth N m δ η hbar h⟩

variable {hbar a b r : ℝ} {g : ℝ → ℝ} {F : ℕ → ℝ → ℝ}

theorem Controlled.difference (hg : Controlled hbar g) (hab : a ≤ b) :
    g b - g a ≤ 2*g b*(b-a) := by
  have he : (-(2*(b-a))+1) * g b ≤ g a := by
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (hg.nonneg b)).trans ?_
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hg.growth hab
  linarith only [he]

theorem Controlled.dist_bound (hg : Controlled hbar g) (ha : a ≤ r) (hb : b ≤ r) :
    dist (g a) (g b) ≤ 2 * cost hbar r * dist a b := by
  have hstep {x y : ℝ} (h : x ≤ y) (hy : y ≤ r) :
      dist (g y) (g x) ≤ 2 * cost hbar r * dist y x := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hg.mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hg.difference h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hg.upper y).trans (cost_mono hbar hy))
        (by norm_num)) (sub_nonneg.mpr h))
  rcases le_total a b with h | h
  · rw [dist_comm,dist_comm a b]
    exact hstep h hb
  exact hstep h ha

theorem Controlled.lip (hg : Controlled hbar g) : LocallyLipschitz g := by
  intro p
  have h := cost_pos hbar (p+1)
  refine ⟨⟨2*cost hbar (p+1),by positivity⟩,Iic (p+1),Iic_mem_nhds (lt_add_one _),?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => hg.dist_bound hx hy

theorem Controlled.continuous (hg : Controlled hbar g) : Continuous g :=
  hg.lip.continuous

theorem control (hF : ∀ i, Controlled hbar (F i)) : VolumeLimit.Control F := by
  intro p ε hε
  have hp : Continuous (fun q : ℝ => 2 * cost hbar (p+1) * dist p q) :=
    continuous_const.mul (continuous_const.dist continuous_id)
  have ht := hp.tendsto p
  rw [dist_self,mul_zero] at ht
  filter_upwards [Iic_mem_nhds (lt_add_one p),ht.eventually_lt_const hε] with q hq he n
  exact ((hF n).dist_bound (lt_add_one p).le hq).trans_lt he

theorem closed (hF : ∀ i, Controlled hbar (F i))
    (ht : ∀ t, Tendsto (fun i => F i t) atTop (𝓝 (g t))) : Controlled hbar g := by
  refine ⟨fun t => ge_of_tendsto (ht t) (Eventually.of_forall fun i => (hF i).nonneg t),
    fun t => le_of_tendsto (ht t) (Eventually.of_forall fun i => (hF i).upper t),
    fun a b h => le_of_tendsto_of_tendsto (ht a) (ht b)
      (Eventually.of_forall fun i => (hF i).mono h),?_⟩
  intro a b h
  exact le_of_tendsto_of_tendsto (ht b) (tendsto_const_nhds.mul (ht a))
    (Eventually.of_forall fun i => (hF i).growth h)

#print axioms Controlled
#print axioms Controlled.nonneg
#print axioms Controlled.upper
#print axioms Controlled.mono
#print axioms Controlled.growth
#print axioms rate_control
#print axioms Controlled.difference
#print axioms Controlled.dist_bound
#print axioms Controlled.lip
#print axioms Controlled.continuous
#print axioms control
#print axioms closed

end ADM.Gowdy.VolumeFloor
