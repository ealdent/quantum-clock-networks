import TorusOsgoodLadder

/-! # Bounded C² symbols have admissible annihilator derivatives -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]

open AntiWick.Infinite (operator_inner analyze_basis mode_ae resolution_sq)

variable {f : Envelope κ} {F : Probe κ}

def selector (i : κ) : ((κ → ℂ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ((2:ℂ)⁻¹) •
    (ContinuousLinearMap.apply ℝ ℂ (axis i 1) +
      (-Complex.I) • ContinuousLinearMap.apply ℝ ℂ (axis i Complex.I))

omit [DecidableEq κ] in
theorem along_eq {g : CF κ} (hg : Differentiable ℝ g) (v z : κ → ℂ) :
    along v g z = fderiv ℝ g z v :=
  ((hg z).hasFDerivAt.hasLineDerivAt v).lineDeriv

theorem selector_eq {g : CF κ} (hg : Differentiable ℝ g) (i : κ) :
    annihilate i g = selector i ∘ fderiv ℝ g := by
  funext z
  simp only [selector,Function.comp_apply,annihilate,partialZ,along_eq hg,
    ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.apply_apply]
  ring

structure BddOne (f : Envelope κ) : Prop where
  smooth : ContDiff ℝ 1 f.val
  bound : ∃ c : ℝ, ∀ z, ‖fderiv ℝ f.val z‖ ≤ c

structure BddTwo (F : Probe κ) : Prop where
  smooth : ContDiff ℝ 2 F.env.val
  first : ∃ c : ℝ, ∀ z, ‖fderiv ℝ F.env.val z‖ ≤ c
  second : ∃ c : ℝ, ∀ z, ‖fderiv ℝ (fderiv ℝ F.env.val) z‖ ≤ c

omit [DecidableEq κ] in
theorem BddOne.diff (h : BddOne f) : Differentiable ℝ f.val :=
  h.smooth.differentiable le_rfl

omit [DecidableEq κ] in
theorem BddOne.cont (h : BddOne f) : Continuous (fderiv ℝ f.val) :=
  h.smooth.continuous_fderiv le_rfl

omit [DecidableEq κ] in
theorem BddTwo.one (h : BddTwo F) : BddOne F.env :=
  ⟨h.smooth.of_le (by norm_num),h.first⟩

theorem BddOne.fst (h : BddOne f) : First f.val := by
  refine ⟨smooth_lines h.diff,mild_bounded f.measurable ⟨_,f.bounded⟩,fun v => ?_⟩
  rw [show along v f.val = fun z => fderiv ℝ f.val z v from funext (along_eq h.diff v)]
  refine mild_bounded (h.cont.clm_apply continuous_const).measurable
    ⟨h.bound.choose * ‖v‖,fun z => ?_⟩
  exact (fderiv ℝ f.val z).le_of_opNorm_le (h.bound.choose_spec z) v

def BddOne.child (h : BddOne f) (i : κ) : Envelope κ where
  val := selector i ∘ fderiv ℝ f.val
  measurable := ((selector i).continuous.comp h.cont).measurable
  cap := ‖selector i‖ * h.bound.choose
  bounded z := ((selector i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h.bound.choose_spec z) (norm_nonneg _))

theorem BddOne.lowers (h : BddOne f) (i : κ) : Lowers i f (h.child i) :=
  ⟨h.fst,congrFun (selector_eq h.diff i)⟩

theorem BddTwo.child (h : BddTwo F) (i : κ) : BddOne (h.one.child i) := by
  have hs : ContDiff ℝ 1 (fderiv ℝ F.env.val) := h.smooth.fderiv_right (by norm_num)
  refine ⟨(selector i).contDiff.comp hs,‖selector i‖ * h.second.choose,fun z => ?_⟩
  have hd := (selector i).hasFDerivAt.comp z ((hs.differentiable le_rfl z).hasFDerivAt)
  change ‖fderiv ℝ (selector i ∘ fderiv ℝ F.env.val) z‖ ≤ _
  rw [hd.fderiv]
  exact ((selector i).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (h.second.choose_spec z) (norm_nonneg _))

def BddTwo.symbol (h : BddTwo F) : Symbol2 κ where
  toProbe := F
  grad i := h.one.child i
  hess i j := (h.child i).child j
  first i := h.one.lowers i
  second i j := (h.child i).lowers j

#print axioms BddTwo.symbol
end ADM.Quantum.Osgood
