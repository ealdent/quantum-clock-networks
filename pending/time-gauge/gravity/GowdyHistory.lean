import GowdyHistoryTopology
import GowdyPhysical

/-! # The log-area constraint for the reduced polarized Gowdy tower

The given two-time unitary is the starting input. Logarithmic area
parametrizes the whole real translation group. The physical quotient
recovers the reduced space at every positive area. -/
noncomputable section
namespace ADM.Gowdy.History
open Physical MeasureTheory
open Weyl (Time)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

def areaAt (s : ℝ) : Time := ⟨Real.exp s,Real.exp_pos s⟩

theorem areaAt_log (t : Time) : areaAt (Real.log t.val) = t :=
  Subtype.ext (Real.exp_log t.property)

theorem areaAt_continuous : Continuous areaAt :=
  Real.continuous_exp.subtype_mk (fun s => Real.exp_pos s)

def gowdy : Dynamics fixed where
  U r s := evolve (areaAt r) (areaAt s)
  self r := evolve_self (areaAt r)
  comp r s t := evolve_comp (areaAt r) (areaAt s) (areaAt t)
  joint := by
    let f := fun p : ℝ × ℝ × fixed => (areaAt p.1,areaAt p.2.1,p.2.2)
    have hf : Continuous f := (areaAt_continuous.comp continuous_fst).prodMk
      ((areaAt_continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
    simpa only [f,Function.comp_def] using evolve_joint.comp hf

abbrev Space := gowdy.Reduced

def atArea (t : Time) : Space ≃ₗᵢ[ℂ] fixed := gowdy.read (Real.log t.val)

theorem atArea_joint : Continuous (fun p : Time × Space => atArea p.1 p.2) := by
  have hl : Continuous (fun t : Time => Real.log t.val) :=
    continuous_subtype_val.log (fun t => t.property.ne')
  have he := gowdy.read_joint.comp
    ((hl.comp (continuous_fst (Y := Space))).prodMk continuous_snd)
  simpa only [Function.comp_def,atArea] using he

theorem transition (s t : Time) (z : Space) : evolve s t (atArea s z) = atArea t z := by
  have he := gowdy.read_transport (Real.log s.val) (Real.log t.val) z
  change evolve (areaAt (Real.log s.val)) (areaAt (Real.log t.val)) (atArea s z) =
    atArea t z at he
  rwa [areaAt_log,areaAt_log] at he

theorem group_action_ae (a : ℝ) (x : Kin fixed) :
    ⇑(gowdy.W a x) =ᵐ[volume] fun s => evolve (areaAt (s-a)) (areaAt s) (x (s-a)) :=
  gowdy.W_ae a x

theorem no_kinematical_state (x : Kin fixed) (hx : ∀ a, gowdy.W a x = x) : x = 0 :=
  gowdy.invariant_zero x hx

theorem area_inner (t : Time) (x y : tests fixed) :
    ⟪atArea t (gowdy.classOf x),atArea t (gowdy.classOf y)⟫_ℂ =
      ∫ a : ℝ, ⟪x.val,gowdy.W a y.val⟫_ℂ := by
  exact ((atArea t).inner_map_map (gowdy.classOf x) (gowdy.classOf y)).trans
    (gowdy.averaged_inner x y)

private theorem read_integral {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (D : Dynamics E) (s : ℝ) (x : tests E) :
    D.read s (D.classOf x) = ∫ r : ℝ, D.U r s (x.val r) := by
  rw [Dynamics.read_apply,Dynamics.coord_classOf,Dynamics.propagated_average]

theorem slice_average (t : Time) (x : tests fixed) :
    atArea t (gowdy.classOf x) = ∫ r : ℝ, evolve (areaAt r) t (x.val r) := by
  exact (read_integral gowdy (Real.log t.val) x).trans (congrArg
    (fun u : Time => ∫ r : ℝ, evolve (areaAt r) u (x.val r)) (areaAt_log t))

theorem area_gauge (t : Time) (x : tests fixed) (a : ℝ) :
    atArea t (gowdy.classOf (gowdy.act a x)) = atArea t (gowdy.classOf x) := by
  exact congrArg (atArea t) (gowdy.classOf_act x a)

theorem all_area_solutions (ψ : Time → fixed)
    (hψ : ∀ s t, evolve s t (ψ s) = ψ t) :
    ∃! z : Space, ∀ t, atArea t z = ψ t := by
  let s := areaAt 0
  refine ⟨(atArea s).symm (ψ s),?_,?_⟩
  · intro t
    rw [← transition s t,LinearIsometryEquiv.apply_symm_apply,hψ]
  · intro z hz
    exact (atArea s).injective ((hz s).trans ((atArea s).apply_symm_apply (ψ s)).symm)

/-- The one physical history whose data at the preparation area s
are the paired Gaussian vacuum. -/
def vacuumHistory (s : Time) : Space := (atArea s).symm vacuum

theorem vacuumHistory_unit (s : Time) : ‖vacuumHistory s‖ = 1 :=
  ((atArea s).symm.norm_map _).trans vacuum_unit

theorem vacuumHistory_at (s t : Time) : atArea t (vacuumHistory s) = state s t := by
  rw [← transition s t,vacuumHistory,LinearIsometryEquiv.apply_symm_apply]
  rfl

#print axioms gowdy
#print axioms atArea_joint
#print axioms transition
#print axioms group_action_ae
#print axioms no_kinematical_state
#print axioms area_inner
#print axioms slice_average
#print axioms area_gauge
#print axioms all_area_solutions
#print axioms vacuumHistory_at
end ADM.Gowdy.History
