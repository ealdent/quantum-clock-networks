import GowdyVolumeSmoothBase
import GowdyVolumeFloorCompact

/-! # Uniform speed control from an initial upper bound

Every closed half-line bounded above has one Lipschitz constant valid
for every member of the family, regardless of the underlying space.
-/

noncomputable section
namespace ADM.Gowdy.VolumeSmooth
open Filter Set VolumeProp VolumeConvex
open VolumePhase (μ action)
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

structure Controlled (D : ℝ) (g : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ g t
  initial : g 0 ≤ D
  mono : Monotone g
  growth : ∀ {x y : ℝ}, x ≤ y → g y ≤ Real.exp (2 * (y-x)) * g x

variable {D x y r : ℝ} {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ}

theorem μ_control {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : Model E} {T V : E →L[ℂ] E} (h : Split A T V) (v : E) (s : ℝ)
    (hD : μ A v s 0 ≤ D) : Controlled D (μ A v s) :=
  ⟨VolumePhase.μ_nonneg A v s, hD, h.μ_monotone v s, fun hxy => μ_growth h v s hxy⟩

theorem Controlled.upper (hg : Controlled D g) (t : ℝ) :
    g t ≤ Real.exp (2 * max t 0) * D := by
  have he := hg.growth (le_max_right t 0)
  rw [sub_zero] at he
  exact (hg.mono (le_max_left t 0)).trans
    (he.trans (mul_le_mul_of_nonneg_left hg.initial (Real.exp_pos _).le))

theorem Controlled.difference (hg : Controlled D g) (h : x ≤ y) :
    g y - g x ≤ 2 * g y * (y-x) := by
  have he : (-(2*(y-x)) + 1) * g y ≤ g x := by
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (hg.nonneg y)).trans ?_
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hg.growth h
  linarith only [he]

theorem Controlled.dist_bound (hg : Controlled D g) (hx : x ≤ r) (hy : y ≤ r) :
    dist (g x) (g y) ≤ 2 * (Real.exp (2 * max r 0) * D) * dist x y := by
  have hstep {a b : ℝ} (h : a ≤ b) (hb : b ≤ r) :
      dist (g b) (g a) ≤ 2 * (Real.exp (2 * max r 0) * D) * dist b a := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg.mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hg.difference h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hg.mono hb).trans (hg.upper r)) (by norm_num))
      (sub_nonneg.mpr h))
  rcases le_total x y with h | h
  · rw [dist_comm, dist_comm x y]
    exact hstep h hy
  exact hstep h hx

theorem Controlled.lip (hg : Controlled D g) : LocallyLipschitz g := by
  intro p
  have hD := (hg.nonneg 0).trans hg.initial
  refine ⟨⟨2 * (Real.exp (2 * max (p+1) 0) * D), by positivity⟩,
    Iic (p+1), Iic_mem_nhds (lt_add_one _), ?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => hg.dist_bound hx hy

theorem Controlled.continuous (hg : Controlled D g) : Continuous g :=
  hg.lip.continuous

theorem control (hG : ∀ i, Controlled D (G i)) : VolumeLimit.Control G := by
  intro p ε hε
  have hp : Continuous (fun q : ℝ => 2 * (Real.exp (2 * max (p+1) 0) * D) * dist p q) :=
    continuous_const.mul (continuous_const.dist continuous_id)
  have ht := hp.tendsto p
  rw [dist_self, mul_zero] at ht
  filter_upwards [Iic_mem_nhds (lt_add_one p), ht.eventually_lt_const hε] with q hq he n
  exact ((hG n).dist_bound (lt_add_one p).le hq).trans_lt he

theorem closed (hG : ∀ i, Controlled D (G i))
    (ht : ∀ t, Tendsto (fun i => G i t) atTop (𝓝 (g t))) : Controlled D g := by
  refine ⟨fun t => ge_of_tendsto (ht t) (Eventually.of_forall fun i => (hG i).nonneg t),
    le_of_tendsto (ht 0) (Eventually.of_forall fun i => (hG i).initial),
    fun a b h => le_of_tendsto_of_tendsto (ht a) (ht b)
      (Eventually.of_forall fun i => (hG i).mono h), ?_⟩
  intro a b h
  exact le_of_tendsto_of_tendsto (ht b) (tendsto_const_nhds.mul (ht a))
    (Eventually.of_forall fun i => (hG i).growth h)

#print axioms Controlled
#print axioms Controlled.nonneg
#print axioms Controlled.initial
#print axioms Controlled.mono
#print axioms Controlled.growth
#print axioms μ_control
#print axioms Controlled.upper
#print axioms Controlled.difference
#print axioms Controlled.dist_bound
#print axioms Controlled.lip
#print axioms Controlled.continuous
#print axioms control
#print axioms closed

end ADM.Gowdy.VolumeSmooth
