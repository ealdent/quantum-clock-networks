import GowdyHistoryAction

/-! # A dense invariant history test space

Use integrable representatives of L² classes. A unit interval with
constant value in the reference frame provides an explicit preimage
of each vector. -/
noncomputable section
namespace ADM.Gowdy.History
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 1050000

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def tests : Submodule ℂ (Kin E) where
  carrier := {x : Kin E | Integrable (⇑x) volume}
  zero_mem' := (integrable_zero _ _ _).congr (Lp.coeFn_zero E 2 volume).symm
  add_mem' {x y} hx hy := by
    change Integrable (⇑x) at hx
    change Integrable (⇑y) at hy
    exact (hx.add hy).congr (Lp.coeFn_add x y).symm
  smul_mem' c x hx := by
    change Integrable (⇑x) at hx
    exact (hx.smul c).congr (Lp.coeFn_smul c x).symm

variable {E}

theorem test_iff (x : Kin E) : x ∈ tests E ↔ Integrable (⇑x) := Iff.rfl

theorem indicator_test {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (x : E) :
    indicatorConstLp 2 hs hf x ∈ tests E := by
  rw [test_iff]
  exact ((integrable_indicator_iff hs).mpr (integrableOn_const hf)).congr
    indicatorConstLp_coeFn.symm

theorem tests_dense : Dense (tests E : Set (Kin E)) := by
  intro x
  refine Lp.induction (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
    (fun y : Kin E => y ∈ (tests E).topologicalClosure) ?_ ?_
    (tests E).isClosed_topologicalClosure x
  · intro c s hs hf
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact (tests E).le_topologicalClosure (indicator_test hs hf.ne c)
  · intro _ _ _ _ _ h g
    exact (tests E).topologicalClosure.add_mem h g

theorem shift_mem (a : ℝ) {x : Kin E} (hx : x ∈ tests E) : shift a x ∈ tests E := by
  rw [test_iff] at hx ⊢
  exact (hx.comp_sub_right a).congr (shift_ae a x).symm

namespace Dynamics
variable (D : Dynamics E)

theorem frame_mem {x : Kin E} (hx : x ∈ tests E) : D.frame x ∈ tests E := by
  rw [test_iff] at hx ⊢
  apply hx.norm.mono' (Lp.memLp _).1
  filter_upwards [D.frame_ae x] with s hs
  rw [hs,LinearIsometryEquiv.norm_map]

theorem back_mem {x : Kin E} (hx : x ∈ tests E) : D.frame.symm x ∈ tests E := by
  rw [test_iff] at hx ⊢
  apply hx.norm.mono' (Lp.memLp _).1
  filter_upwards [D.back_ae x] with s hs
  rw [hs,LinearIsometryEquiv.norm_map]

theorem W_mem (a : ℝ) {x : Kin E} (hx : x ∈ tests E) : D.W a x ∈ tests E :=
  D.frame_mem (shift_mem a (D.back_mem hx))

def act (a : ℝ) (x : tests E) : tests E := ⟨D.W a x.val,D.W_mem a x.property⟩

theorem back_integrable (x : tests E) : Integrable (⇑(D.frame.symm x.val)) :=
  D.back_mem x.property

def average : tests E →ₗ[ℂ] E where
  toFun x := ∫ s : ℝ, D.frame.symm x.val s
  map_add' x y := by
    rw [Submodule.coe_add,map_add,← integral_add (D.back_integrable x) (D.back_integrable y)]
    exact integral_congr_ae (Lp.coeFn_add _ _)
  map_smul' c x := by
    rw [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply,← integral_smul]
    exact integral_congr_ae (Lp.coeFn_smul _ _)

theorem average_apply (x : tests E) :
    D.average x = ∫ s : ℝ, D.U s 0 (x.val s) := integral_congr_ae (D.back_ae x.val)

theorem average_act (a : ℝ) (x : tests E) : D.average (D.act a x) = D.average x := by
  change (∫ s : ℝ, D.frame.symm (D.W a x.val) s) = ∫ s : ℝ, D.frame.symm x.val s
  rw [back_W]
  exact (integral_congr_ae (shift_ae a (D.frame.symm x.val))).trans
    (integral_sub_right_eq_self _ a)

private theorem finite_window : volume (Icc (0:ℝ) 1) ≠ ⊤ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

def prepare (x : E) : tests E :=
  ⟨D.frame (indicatorConstLp 2 measurableSet_Icc finite_window x),
    D.frame_mem (indicator_test measurableSet_Icc finite_window x)⟩

variable [CompleteSpace E]

theorem average_prepare (x : E) : D.average (D.prepare x) = x := by
  let y := indicatorConstLp 2 measurableSet_Icc finite_window x
  change (∫ s : ℝ, D.frame.symm (D.frame y) s) = x
  rw [LinearIsometryEquiv.symm_apply_apply]
  have he : ⇑y =ᵐ[volume] (Icc (0:ℝ) 1).indicator (fun _ => x) := indicatorConstLp_coeFn
  rw [integral_congr_ae he,integral_indicator measurableSet_Icc,setIntegral_const,
    measureReal_def,Real.volume_Icc]
  simp

theorem average_surjective : Function.Surjective D.average :=
  fun x => ⟨D.prepare x,D.average_prepare x⟩

#print axioms tests_dense
#print axioms W_mem
#print axioms average_act
#print axioms average_surjective
end Dynamics
end ADM.Gowdy.History
