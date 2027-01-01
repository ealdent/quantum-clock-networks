import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Hilbert-valued histories over the entire real line

The Lebesgue translation representation is jointly strongly continuous.
Its invariant subspace in L² is zero, including for infinite-dimensional
fibres. -/
noncomputable section
namespace ADM.Gowdy.History
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 1000000

abbrev Kin (E : Type) [NormedAddCommGroup E] := Lp E 2 (volume : Measure ℝ)
abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E ≃ₗᵢ[ℂ] E

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def tau (a : ℝ) : Kin E →ₗᵢ[ℂ] Kin E :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun s => s - a) (measurePreserving_sub_right volume a)

private theorem tau_ae (a : ℝ) (x : Kin E) :
    ⇑(tau a x) =ᵐ[volume] fun s => x (s-a) :=
  Lp.coeFn_compMeasurePreserving x (measurePreserving_sub_right volume a)

private theorem tau_zero (x : Kin E) : tau 0 x = x := by
  apply Lp.ext
  simpa only [sub_zero] using tau_ae 0 x

private theorem tau_add (a b : ℝ) (x : Kin E) : tau (a+b) x = tau a (tau b x) := by
  apply Lp.ext
  filter_upwards [tau_ae (a+b) x,tau_ae a (tau b x),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae (tau_ae b x)]
    with t ht ha hb
  rw [ht,ha,hb,sub_sub]

def shift (a : ℝ) : Op (Kin E) where
  __ := tau a
  invFun := tau (-a)
  left_inv x := by change tau (-a) (tau a x) = x; rw [← tau_add,neg_add_cancel,tau_zero]
  right_inv x := by change tau a (tau (-a) x) = x; rw [← tau_add,add_neg_cancel,tau_zero]

theorem shift_ae (a : ℝ) (x : Kin E) :
    ⇑(shift a x) =ᵐ[volume] fun s => x (s-a) := tau_ae a x

theorem shift_zero (x : Kin E) : shift 0 x = x := tau_zero x

theorem shift_add (a b : ℝ) (x : Kin E) :
    shift (a+b) x = shift a (shift b x) := tau_add a b x

theorem shift_joint :
    Continuous (fun p : ℝ × Kin E => shift p.1 p.2) := by
  let g : C(ℝ × ℝ, ℝ) := ⟨fun p => p.2 - p.1, continuous_snd.sub continuous_fst⟩
  have hg : Continuous (fun p : ℝ × Kin E => g.curry p.1) :=
    g.curry.continuous.comp continuous_fst
  exact continuous_snd.compMeasurePreservingLp hg
    (fun p => measurePreserving_sub_right volume p.1) (by norm_num : (2:ℝ≥0∞) ≠ ⊤)

/-- Fubini avoids requiring a single exceptional null set for all
uncountably many translations. -/
theorem shift_invariant_zero (x : Kin E) (hx : ∀ a : ℝ, shift a x = x) : x = 0 := by
  let r : ℝ → ℝ := fun t => ‖x t‖ ^ 2
  have hr : Integrable r := (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  have hm : Measurable r := (Lp.stronglyMeasurable x).norm.measurable.pow_const 2
  have ha (a : ℝ) : ∀ᵐ t, r (t-a) = r t := by
    have he := shift_ae a x
    rw [hx a] at he
    filter_upwards [he] with t ht
    exact congrArg (fun z : E => ‖z‖^2) ht.symm
  have hs : ∀ᵐ t : ℝ, ∀ᵐ a : ℝ, r (t-a) = r t :=
    (Measure.ae_ae_comm (p := fun a t => r (t-a) = r t)
      (measurableSet_eq_fun (hm.comp (measurable_snd.sub measurable_fst))
        (hm.comp measurable_snd))).mp (Eventually.of_forall ha)
  apply Lp.ext
  filter_upwards [hs,Lp.coeFn_zero E 2 (volume : Measure ℝ)] with t ht hz
  have hc : Integrable (fun _a : ℝ => r t) := (hr.comp_sub_left t).congr ht
  rcases integrable_const_iff.mp hc with hzero|hfinite
  · rw [hz,Pi.zero_apply]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · exact False.elim ((measure_lt_top (volume : Measure ℝ) univ).ne Real.volume_univ)

#print axioms shift_add
#print axioms shift_joint
#print axioms shift_invariant_zero
end ADM.Gowdy.History
