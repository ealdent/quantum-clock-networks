import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A Hilbert realization of differentiable relative profiles

Take the sector 0 ≤ d ≤ 1, where d is the difference of two readings.
It is accessible for every positive first reading. Lebesgue measure
and this sector are choices. Null profiles are identified before
completion. The representation theorem below proves density directly.
-/

noncomputable section
namespace RelativeProfiles
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ComplexConjugate

abbrev ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
abbrev H := Lp ℂ 2 ν

theorem total : ν univ = 1 := by
  rw [ν, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

instance : IsProbabilityMeasure ν := ⟨total⟩

theorem mem {p : ℝ → ℂ} (hp : Differentiable ℝ p) : MemLp p 2 ν :=
  (memLp_two_iff_integrable_sq_norm hp.continuous.aestronglyMeasurable).mpr
    ((hp.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)

def packet (p : ℝ → ℂ) (hp : Differentiable ℝ p) : H := (mem hp).toLp p

theorem packet_ae (p : ℝ → ℂ) (hp : Differentiable ℝ p) : ⇑(packet p hp) =ᵐ[ν] p :=
  (mem hp).coeFn_toLp

/-- On differentiable profiles the quotient identifies precisely those
    agreeing throughout the closed interval, including its endpoints. -/
theorem packet_eq_iff {p q : ℝ → ℂ} (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) :
    packet p hp = packet q hq ↔ EqOn p q (Icc 0 1) := by
  constructor
  · intro e
    have a := packet_ae p hp
    rw [e] at a
    exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one (a.symm.trans (packet_ae q hq))
      hp.continuous.continuousOn hq.continuous.continuousOn
  · intro e
    apply Lp.ext
    refine (packet_ae p hp).trans (EventuallyEq.trans ?_ (packet_ae q hq).symm)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact e hx

theorem packet_smul (c : ℂ) {p : ℝ → ℂ} (hp : Differentiable ℝ p) :
    packet (c • p) (differentiable_const _ |>.smul hp) = c • packet p hp :=
  MemLp.toLp_const_smul c (mem hp)

def realizable : Submodule ℂ H where
  carrier := {y | ∃ (p : ℝ → ℂ) (hp : Differentiable ℝ p), packet p hp = y}
  zero_mem' := ⟨fun _ => 0, differentiable_const _, by
    exact Lp.ext ((packet_ae _ _).trans (Lp.coeFn_zero _ _ _).symm)⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, hp.add hq, MemLp.toLp_add (mem hp) (mem hq)⟩
  smul_mem' := by
    rintro c _ ⟨p, hp, rfl⟩
    exact ⟨c • p, _, packet_smul c hp⟩

/-- Smooth functions converging to a sharp threshold off the boundary. -/
private def step (r : ℝ) (n : ℕ) (x : ℝ) : ℝ := Real.exp (-Real.exp (n * (x - r)))

private theorem smooth_step (r : ℝ) (n : ℕ) :
    Differentiable ℝ (fun x => (step r n x : ℂ)) := by
  have h : Differentiable ℝ (step r n) := by unfold step; fun_prop
  exact fun x => (h x).hasDerivAt.ofReal_comp.differentiableAt

private theorem step_ae (r : ℝ) :
    ∀ᵐ x ∂ν, Tendsto (fun n => step r n x) atTop (𝓝 ((Iic r).indicator (fun _ => (1 : ℝ)) x)) := by
  have n : ∀ᵐ x ∂ν, x ≠ r := by rw [ae_iff]; simp
  filter_upwards [n] with x hx
  rcases lt_or_gt_of_ne hx with lt | gt
  · rw [indicator_of_mem (mem_Iic.mpr lt.le)]
    have low := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr lt))
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto _).comp low.neg
  · rw [indicator_of_notMem (show x ∉ Iic r by exact not_le.mpr gt)]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr gt)))

private theorem annihilates {y : H} (h : y ∈ realizableᗮ) (f : ℝ → ℝ)
    (hf : Differentiable ℝ (fun x => (f x : ℂ))) :
    ∫ x, (f x : ℂ) * y x ∂ν = 0 := by
  have e := (realizable.mem_orthogonal _).mp h _ ⟨_, hf, rfl⟩
  rw [L2.inner_def] at e
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards [packet_ae _ hf] with x hx
  rw [RCLike.inner_apply, hx, Complex.conj_ofReal, mul_comm]

private theorem zero_below {y : H} (h : y ∈ realizableᗮ) (r : ℝ) : ∫ x in Iic r, y x ∂ν = 0 := by
  have i := (Lp.memLp y).integrable (by norm_num)
  have lim : Tendsto (fun n => ∫ x, (step r n x : ℂ) * y x ∂ν) atTop
      (𝓝 (∫ x, (Iic r).indicator (⇑y) x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖y x‖)
      (Eventually.of_forall fun n => (smooth_step r n).continuous.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable y)) (Eventually.of_forall fun n =>
          Eventually.of_forall fun x => ?_) i.norm ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, step, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Real.exp_pos _).le))
    · filter_upwards [step_ae r] with x hx
      have q := ((Complex.continuous_ofReal.tendsto _).comp hx).mul_const (y x)
      by_cases a : x ∈ Iic r <;> simpa [a, Function.comp_def] using q
  rw [integral_indicator measurableSet_Iic] at lim
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr fun n =>
    (annihilates h (step r n) (smooth_step _ _)).symm)

/-- Half-lines generate the Borel sets. Orthogonality to all profiles
    therefore forces the integral to vanish on every measurable set. -/
theorem total_profiles : realizableᗮ = ⊥ := by
  refine eq_bot_iff.mpr fun y h => ?_
  have i := (Lp.memLp y).integrable (by norm_num)
  have z : ∫ x, y x ∂ν = 0 := by simpa using annihilates h (fun _ => 1) (by simp)
  refine Lp.ext ((i.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs hfin => ?_).trans
    (Lp.coeFn_zero _ _ _).symm)
  clear hfin
  have gen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iic) :=
    borel_eq_generateFrom_Iic ℝ
  induction s, hs using MeasurableSpace.induction_on_inter gen isPiSystem_Iic with
  | empty => simp
  | basic t ht =>
    obtain ⟨r, rfl⟩ := ht
    exact zero_below h r
  | compl t ht e => rw [setIntegral_compl ht i, z, e, sub_zero]
  | iUnion f hd hf ih => simp [integral_iUnion hf hd i.integrableOn, ih]

/-- The completion of the differentiable profiles is all of the chosen L² space. -/
theorem dense : Dense {y : H | ∃ (p : ℝ → ℂ) (hp : Differentiable ℝ p), packet p hp = y} := by
  have e := realizable.topologicalClosure_eq_top_iff.mpr total_profiles
  intro y
  change y ∈ closure (realizable : Set H)
  rw [← Submodule.topologicalClosure_coe, e]
  exact Submodule.mem_top

#print axioms packet_eq_iff
#print axioms total_profiles
#print axioms dense
end RelativeProfiles
