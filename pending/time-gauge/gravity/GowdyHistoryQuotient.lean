import GowdyHistoryRigging

/-! # Hilbert quotient for the averaged history form

The quotient is algebraic before giving it the norm of the averaged
positive form. Its identification with E is onto and isometric, so
the physical space is already complete. -/
noncomputable section
namespace ADM.Gowdy.History.Dynamics
open MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : Dynamics E)

/-- Keep the physical norm separate from the quotient seminorm
inherited from the history L² topology. -/
def Reduced : Type := (tests E) ⧸ LinearMap.ker D.average

instance reducedAdd : AddCommGroup D.Reduced :=
  inferInstanceAs (AddCommGroup ((tests E) ⧸ LinearMap.ker D.average))

instance reducedModule : Module ℂ D.Reduced :=
  inferInstanceAs (Module ℂ ((tests E) ⧸ LinearMap.ker D.average))

def classOf : tests E →ₗ[ℂ] D.Reduced := (LinearMap.ker D.average).mkQ

theorem classOf_eq (x y : tests E) :
    D.classOf x = D.classOf y ↔ x - y ∈ LinearMap.ker D.average :=
  Submodule.Quotient.eq _

theorem classOf_surjective : Function.Surjective D.classOf :=
  (LinearMap.ker D.average).mkQ_surjective

variable [CompleteSpace E]

def coord : D.Reduced ≃ₗ[ℂ] E :=
  D.average.quotKerEquivOfSurjective D.average_surjective

theorem coord_classOf (x : tests E) : D.coord (D.classOf x) = D.average x :=
  D.average.quotKerEquivOfSurjective_apply_mk D.average_surjective x

instance reducedNorm : NormedAddCommGroup D.Reduced :=
  NormedAddCommGroup.induced _ _ D.coord D.coord.injective

instance reducedInner : InnerProductSpace ℂ D.Reduced where
  __ := NormedSpace.induced ℂ D.Reduced E D.coord
  inner x y := ⟪D.coord x,D.coord y⟫_ℂ
  norm_sq_eq_re_inner x := (inner_self_eq_norm_sq (𝕜 := ℂ) (D.coord x)).symm
  conj_inner_symm x y := inner_conj_symm _ _
  add_left x y z := by rw [map_add,inner_add_left]
  smul_left x y c := by rw [map_smul,inner_smul_left]

def identify : D.Reduced ≃ₗᵢ[ℂ] E where
  __ := D.coord
  norm_map' _ := rfl

instance reducedComplete : CompleteSpace D.Reduced :=
  D.identify.toIsometryEquiv.completeSpace_iff.mpr inferInstance

theorem averaged_inner (x y : tests E) :
    ⟪D.classOf x,D.classOf y⟫_ℂ = ∫ a : ℝ, ⟪x.val,D.W a y.val⟫_ℂ := by
  change ⟪D.coord (D.classOf x),D.coord (D.classOf y)⟫_ℂ = _
  rw [coord_classOf,coord_classOf,group_average]

theorem same_class_iff (x y : tests E) :
    D.classOf x = D.classOf y ↔
      (∫ a : ℝ, ⟪(x-y).val,D.W a (x-y).val⟫_ℂ) = 0 := by
  rw [classOf_eq,group_null]

theorem classOf_act (x : tests E) (a : ℝ) : D.classOf (D.act a x) = D.classOf x := by
  apply D.coord.injective
  rw [coord_classOf,coord_classOf,average_act]

/-- A clock reading is evaluation of the averaged solution, which
exists for every real slice. -/
def read (s : ℝ) : D.Reduced ≃ₗᵢ[ℂ] E := D.identify.trans (D.U 0 s)

theorem read_apply (s : ℝ) (z : D.Reduced) : D.read s z = D.U 0 s (D.coord z) := rfl

theorem read_classOf (s : ℝ) (x : tests E) :
    D.read s (D.classOf x) = ∫ a : ℝ, D.U (s-a) s (x.val (s-a)) := by
  rw [read_apply,coord_classOf,orbit_average]

theorem read_joint : Continuous (fun p : ℝ × D.Reduced => D.read p.1 p.2) :=
  D.joint.comp (continuous_const.prodMk
    (continuous_fst.prodMk (D.identify.continuous.comp continuous_snd)))

theorem read_transport (r s : ℝ) (z : D.Reduced) : D.U r s (D.read r z) = D.read s z := by
  rw [read_apply,read_apply,D.comp]

theorem read_invariant (z : D.Reduced) (a s : ℝ) :
    D.U (s-a) s (D.read (s-a) z) = D.read s z := D.read_transport _ _ _

theorem all_solutions (ψ : ℝ → E) (hψ : ∀ a s, D.U (s-a) s (ψ (s-a)) = ψ s) :
    ∃! z : D.Reduced, ∀ s, D.read s z = ψ s := by
  refine ⟨(D.read 0).symm (ψ 0),?_,?_⟩
  · intro s
    rw [← D.read_transport 0 s,LinearIsometryEquiv.apply_symm_apply]
    simpa only [sub_self] using hψ s s
  · intro z hz
    exact (D.read 0).injective ((hz 0).trans ((D.read 0).apply_symm_apply (ψ 0)).symm)

#print axioms classOf_surjective
#print axioms reducedComplete
#print axioms averaged_inner
#print axioms same_class_iff
#print axioms classOf_act
#print axioms read_classOf
#print axioms read_joint
#print axioms all_solutions
end ADM.Gowdy.History.Dynamics
