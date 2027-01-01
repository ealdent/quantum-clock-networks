import GowdyArealFreeBase
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Momentum multipliers and free evolution

A continuous real phase gives a unitary multiplier on Hilbert-valued
sections. Strong continuity follows by dominated convergence for the
actual phase functions, without selecting simultaneous representatives.
-/
noncomputable section
namespace ADM.Gowdy.ArealFree
open History MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem phase_mem (f : ℝ → ℝ) (hf : Continuous f) (x : Kin E) :
    MemLp (fun p => Weyl.phase (f p) • x p) 2 (volume : Measure ℝ) :=
  (Lp.memLp x).congr_norm
    ((Weyl.phase_cont.comp hf).aestronglyMeasurable.smul (Lp.memLp x).1)
    (Eventually.of_forall fun p => by rw [norm_smul,Weyl.phase_norm,one_mul])

private def phaseMap (f : ℝ → ℝ) (hf : Continuous f) (x : Kin E) : Kin E :=
  (phase_mem f hf x).toLp _

private theorem phaseMap_ae (f : ℝ → ℝ) (hf : Continuous f) (x : Kin E) :
    ⇑(phaseMap f hf x) =ᵐ[volume] fun p => Weyl.phase (f p) • x p :=
  (phase_mem f hf x).coeFn_toLp

private def phaseIso (f : ℝ → ℝ) (hf : Continuous f) : Kin E →ₗᵢ[ℂ] Kin E where
  toFun := phaseMap f hf
  map_add' x y := by
    apply Lp.ext
    filter_upwards [phaseMap_ae f hf (x+y),Lp.coeFn_add x y,
      Lp.coeFn_add (phaseMap f hf x) (phaseMap f hf y),
      phaseMap_ae f hf x,phaseMap_ae f hf y] with p h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,h₃,Pi.add_apply,Pi.add_apply,h₄,h₅,smul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [phaseMap_ae f hf (c • x),Lp.coeFn_smul c x,
      Lp.coeFn_smul c (phaseMap f hf x),phaseMap_ae f hf x] with p h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply,h₁,h₂,h₃,Pi.smul_apply,h₄]
    exact smul_comm _ _ _
  norm_map' x := by
    change ‖phaseMap f hf x‖ = ‖x‖
    rw [Lp.norm_def,Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae
    filter_upwards [phaseMap_ae f hf x] with p hp
    rw [hp,norm_smul,Weyl.phase_norm,one_mul]

/-- Pointwise multiplication by the phase of a continuous real function. -/
def multiply (f : ℝ → ℝ) (hf : Continuous f) : Op (Kin E) :=
  LinearIsometryEquiv.ofSurjective (phaseIso f hf) (by
    intro x
    refine ⟨phaseMap _ hf.neg x,?_⟩
    change phaseMap f hf (phaseMap _ hf.neg x) = x
    apply Lp.ext
    filter_upwards [phaseMap_ae f hf (phaseMap _ hf.neg x),phaseMap_ae _ hf.neg x]
      with p hp h
    rw [hp,h,smul_smul,← Weyl.phase_add,add_neg_cancel,Weyl.phase_zero,one_smul])

theorem multiply_ae (f : ℝ → ℝ) (hf : Continuous f) (x : Kin E) :
    ⇑(multiply f hf x) =ᵐ[volume] fun p => Weyl.phase (f p) • x p :=
  phaseMap_ae f hf x

theorem multiply_lift (f : ℝ → ℝ) (hf : Continuous f) (V : Op E) (x : Kin E) :
    multiply f hf (lift V x) = lift V (multiply f hf x) := by
  apply Lp.ext
  filter_upwards [multiply_ae f hf (lift V x),lift_ae V x,
    lift_ae V (multiply f hf x),multiply_ae f hf x] with p hp hq hr ht
  rw [hp,hq,hr,ht,map_smul]

private theorem norm_sq_integral (x : Kin E) :
    ‖x‖ ^ 2 = ∫ p : ℝ, ‖x p‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner x x)]
  simp only [inner_self_eq_norm_sq]

/-- Pointwise convergence of phases gives strong convergence on the full space. -/
theorem multiply_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ i, Continuous (f i)) (hg : Continuous g)
    (h : ∀ᵐ p ∂(volume : Measure ℝ), Tendsto (fun i => f i p) l (𝓝 (g p))) (x : Kin E) :
    Tendsto (fun i => multiply (f i) (hf i) x) l (𝓝 (multiply g hg x)) := by
  let F := fun i p => ‖Weyl.phase (f i p) • x p - Weyl.phase (g p) • x p‖ ^ 2
  have hm (i : ι) : AEStronglyMeasurable (F i) (volume : Measure ℝ) :=
    ((((phase_mem _ (hf i) x).1.sub (phase_mem _ hg x).1).norm.aemeasurable).pow_const
      2).aestronglyMeasurable
  have hb (i : ι) (p : ℝ) : ‖F i p‖ ≤ 4 * ‖x p‖^2 := by
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have k := norm_sub_le (Weyl.phase (f i p) • x p) (Weyl.phase (g p) • x p)
    simp only [norm_smul,Weyl.phase_norm,one_mul] at k
    exact (pow_le_pow_left₀ (norm_nonneg _) k 2).trans_eq (by ring)
  have hi : Integrable (fun p => ‖x p‖^2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  have ht : Tendsto (fun i => ∫ p : ℝ, F i p) l (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => 4 * ‖x p‖^2)
      (Eventually.of_forall hm)
      (Eventually.of_forall fun i => Eventually.of_forall (hb i)) (hi.const_mul 4) ?_
    filter_upwards [h] with p hp
    have hh := ((Weyl.phase_cont.tendsto _).comp hp).smul_const (x p)
    simpa only [F,Function.comp_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      using (hh.sub_const (Weyl.phase (g p) • x p)).norm.pow 2
  rw [integral_zero] at ht
  have hs : Tendsto (fun i => ‖multiply (f i) (hf i) x - multiply g hg x‖ ^ 2) l
      (𝓝 0) := by
    refine ht.congr fun i => ?_
    rw [norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (multiply (f i) (hf i) x) (multiply g hg x),
      multiply_ae _ (hf i) x,multiply_ae _ hg x] with p hp hq hr
    rw [hp,Pi.sub_apply,hq,hr]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

theorem multiply_joint {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (h : ∀ p, Continuous (fun i => f i p)) :
    Continuous (fun z : ι × Kin E => multiply (f z.1) (hf z.1) z.2) := by
  apply joint_of_strong (fun i => multiply (f i) (hf i))
  intro x
  exact continuous_iff_continuousAt.mpr fun i => multiply_tendsto hf (hf i)
    (Eventually.of_forall fun p => (h p).tendsto i) x

/-- Evolution by the homogeneous kinetic energy in logarithmic time. -/
def U (t : ℝ) : Op (Kin E) := multiply (fun p => -(t * p ^ 2 / 2)) (by fun_prop)

theorem U_ae (t : ℝ) (x : Kin E) :
    ⇑(U t x) =ᵐ[volume] fun p => Weyl.phase (-(t * p ^ 2 / 2)) • x p :=
  multiply_ae (fun p => -(t * p ^ 2 / 2)) (by fun_prop) x

theorem U_zero (x : Kin E) : U 0 x = x := by
  apply Lp.ext
  filter_upwards [U_ae 0 x] with p hp
  rw [hp,zero_mul,zero_div,neg_zero,Weyl.phase_zero,one_smul]

theorem U_add (t s : ℝ) (x : Kin E) : U (t+s) x = U t (U s x) := by
  apply Lp.ext
  filter_upwards [U_ae (t+s) x,U_ae t (U s x),U_ae s x] with p hp hq hr
  rw [hp,hq,hr,smul_smul,← Weyl.phase_add,add_mul,add_div,neg_add]

theorem U_symm (t : ℝ) : (U (E := E) t).symm = U (-t) := by
  ext1 x
  apply (U t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,← U_add,add_neg_cancel,U_zero]

theorem U_joint : Continuous (fun p : ℝ × Kin E => U p.1 p.2) :=
  multiply_joint (fun t p => -(t * p ^ 2 / 2)) (by intro t; fun_prop)
    (by intro p; fun_prop)

theorem U_lift (t : ℝ) (V : Op E) (x : Kin E) :
    U t (lift V x) = lift V (U t x) :=
  multiply_lift (fun p => -(t * p ^ 2 / 2)) (by fun_prop) V x

#print axioms multiply
#print axioms multiply_ae
#print axioms multiply_lift
#print axioms multiply_tendsto
#print axioms multiply_joint
#print axioms U
#print axioms U_ae
#print axioms U_zero
#print axioms U_add
#print axioms U_symm
#print axioms U_joint
#print axioms U_lift

end ADM.Gowdy.ArealFree
