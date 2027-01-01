import SliceDescentBase

/-! Pointwise endomorphism fields descend to the represented space. -/

noncomputable section
namespace ADM.Slice.Direct.Core
open MeasureTheory

variable {f : Frame} {S : Finset X} (C : Core f S)

private def pointwise (L : ↥C.algebra) : Module.End ℂ ↥C.D where
  toFun z := ⟨fun r => L.val r (z.val r), (C.mem_algebra.mp L.property) z.val z.property⟩
  map_add' z w := Subtype.ext (funext fun r => map_add (L.val r) (z.val r) (w.val r))
  map_smul' c z := Subtype.ext (funext fun r => map_smul (L.val r) c (z.val r))

/-- Equality of representatives holds on one conull set for the full fibre,
so applying an arbitrary core-preserving field respects this equality. -/
private theorem pointwise_congr (L : ↥C.algebra) {z w : ↥C.D} (h : C.rep z = C.rep w) :
    C.rep (C.pointwise L z) = C.rep (C.pointwise L w) := by
  apply (C.rep_eq_iff _ _).mpr
  filter_upwards [(C.rep_eq_iff z w).mp h] with r hr using congrArg (L.val r) hr

private theorem exists_split : ∃ j : ↥C.space →ₗ[ℂ] ↥C.D, C.rep.comp j = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective C.rep (LinearMap.range_eq_top.mpr C.rep_surjective)

private def descended (L : ↥C.algebra) : Module.End ℂ ↥C.space :=
  C.rep.comp ((C.pointwise L).comp C.exists_split.choose)

private theorem descended_rep (L : ↥C.algebra) (z : ↥C.D) :
    C.descended L (C.rep z) = C.rep (C.pointwise L z) := by
  apply C.pointwise_congr L
  exact LinearMap.congr_fun C.exists_split.choose_spec (C.rep z)

/-- The unital representation of all core-preserving fields. The splitting
used to construct the linear maps disappears in the representative formula. -/
def act : ↥C.algebra →ₐ[ℂ] Module.End ℂ ↥C.space where
  toFun := C.descended
  map_zero' := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨z,rfl⟩ := C.rep_surjective y
    rw [C.descended_rep]
    exact map_zero C.rep
  map_one' := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨z,rfl⟩ := C.rep_surjective y
    rw [C.descended_rep]
    rfl
  map_add' L M := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨z,rfl⟩ := C.rep_surjective y
    rw [LinearMap.add_apply,C.descended_rep,C.descended_rep,C.descended_rep,← map_add]
    rfl
  map_mul' L M := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨z,rfl⟩ := C.rep_surjective y
    rw [Module.End.mul_apply,C.descended_rep,C.descended_rep,C.descended_rep]
    rfl
  commutes' c := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨z,rfl⟩ := C.rep_surjective y
    rw [C.descended_rep]
    exact map_smul C.rep c z

theorem act_rep (L : ↥C.algebra) (z : ↥C.D) :
    C.act L (C.rep z) =
      C.rep ⟨fun r => L.val r (z.val r), (C.mem_algebra.mp L.property) z.val z.property⟩ :=
  C.descended_rep L z

theorem act_ae (L : ↥C.algebra) (z : ↥C.D) (A : Surface) :
    ⇑((C.act L (C.rep z)).val A) =ᵐ[volume] fun r => (L.val r (z.val r)).val A := by
  rw [C.act_rep]
  exact C.rep_ae _ A

#print axioms act
#print axioms act_rep
#print axioms act_ae

end ADM.Slice.Direct.Core
