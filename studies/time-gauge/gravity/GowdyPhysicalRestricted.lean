import GowdyPhysicalEvolution

/-! # The residual physical Hilbert space carries exact unitary evolution -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Position₂
open Weyl (Time)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

def evolve (s t : Time) : Op fixed where
  toFun x := ⟨evolution s t x.val,evolution_fixed s t x⟩
  invFun x := ⟨evolution t s x.val,evolution_fixed t s x⟩
  map_add' x y := Subtype.ext (map_add (evolution s t) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (evolution s t) c x.val)
  norm_map' x := (evolution s t).norm_map x.val
  left_inv x := Subtype.ext ((composition s t s x.val).trans (identity s x.val))
  right_inv x := Subtype.ext ((composition t s t x.val).trans (identity t x.val))

theorem evolve_val (s t : Time) (x : fixed) :
    (evolve s t x).val = evolution s t x.val := rfl

theorem evolve_symm (s t : Time) : (evolve s t).symm = evolve t s := by
  apply LinearIsometryEquiv.ext
  intro x
  rfl

theorem evolve_self (s : Time) (x : fixed) : evolve s s x = x :=
  Subtype.ext (identity s x.val)

theorem evolve_comp (s t u : Time) (x : fixed) :
    evolve t u (evolve s t x) = evolve s u x :=
  Subtype.ext (composition s t u x.val)

theorem evolve_joint :
    Continuous (fun z : Time × Time × fixed => evolve z.1 z.2.1 z.2.2) := by
  let f : Time × Time × fixed → Time × Time × Sector := fun z => (z.1,z.2.1,z.2.2.val)
  have hf : Continuous f :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have he := continuity.comp hf
  apply continuous_induced_rng.mpr
  simpa only [Function.comp_def,f,evolve_val] using he

def state (s t : Time) : fixed := evolve s t vacuum

theorem state_val (s t : Time) : (state s t).val = evolution s t vacuumKet := rfl

theorem state_unit (s t : Time) : ‖state s t‖ = 1 :=
  ((evolve s t).norm_map _).trans vacuum_unit

theorem state_continuous : Continuous (fun z : Time × Time => state z.1 z.2) := by
  have hf : Continuous (fun z : Time × Time => (z.1,z.2,vacuum)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have he := evolve_joint.comp hf
  simpa only [Function.comp_def,state] using he

theorem state_rotational (s t : Time) (θ : ℕ → ℝ) :
    rotate θ (state s t).val = (state s t).val := by
  rw [state_val,evolution_rotate,rotate_vacuum]

#print axioms evolve
#print axioms evolve_comp
#print axioms evolve_joint
#print axioms state_unit
#print axioms state_continuous
#print axioms state_rotational
end ADM.Gowdy.Physical
