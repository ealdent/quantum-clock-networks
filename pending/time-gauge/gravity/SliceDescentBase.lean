import SliceCommonNull

/-! Common invariant cores and their represented sections. -/

noncomputable section
namespace ADM.Slice.Direct
open MeasureTheory

abbrev Sections (f : Frame) (S : Finset X) := ℝ → ↥(domain f S ℂ)
abbrev Fields (f : Frame) (S : Finset X) := ℝ → Module.End ℂ ↥(domain f S ℂ)

structure Core (f : Frame) (S : Finset X) where
  D : Submodule ℂ (Sections f S)
  mem : ∀ z ∈ D, (fun r => (z r).val) ∈ raw

namespace Core
variable {f : Frame} {S : Finset X} (C : Core f S)

/-- Evaluate each section at each surface, taking the Hilbert class in the
real parameter. -/
def sectionMap : ↥C.D →ₗ[ℂ] (Surface → Shift.H) where
  toFun z := lift ⟨fun r => (z.val r).val, C.mem z.val z.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def space : Submodule ℂ (Surface → Shift.H) := LinearMap.range C.sectionMap

def rep : ↥C.D →ₗ[ℂ] ↥C.space := LinearMap.rangeRestrict C.sectionMap

theorem rep_surjective : Function.Surjective C.rep :=
  LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict C.sectionMap)

theorem rep_ae (z : ↥C.D) (A : Surface) :
    ⇑((C.rep z).val A) =ᵐ[volume] fun r => (z.val r).val A :=
  lift_ae ⟨_,C.mem z.val z.property⟩ A

theorem rep_eq_iff (z w : ↥C.D) :
    C.rep z = C.rep w ↔ ∀ᵐ r ∂(volume : Measure ℝ), z.val r = w.val r := by
  rw [← Subtype.val_inj]
  exact (lift_eq_iff ⟨_,C.mem z.val z.property⟩ ⟨_,C.mem w.val w.property⟩).trans
    ⟨fun h => h.mono fun _ he => Subtype.ext he,
      fun h => h.mono fun _ he => congrArg Subtype.val he⟩

/-- All pointwise endomorphism fields leaving the common core invariant. -/
def algebra : Subalgebra ℂ (Fields f S) where
  carrier := {L | ∀ z ∈ C.D, (fun r => L r (z r)) ∈ C.D}
  add_mem' hL hM z hz := C.D.add_mem (hL z hz) (hM z hz)
  mul_mem' hL hM z hz := hL _ (hM z hz)
  algebraMap_mem' c _ hz := C.D.smul_mem c hz

theorem mem_algebra {L : Fields f S} :
    L ∈ C.algebra ↔ ∀ z ∈ C.D, (fun r => L r (z r)) ∈ C.D := Iff.rfl

#print axioms rep_surjective
#print axioms rep_eq_iff
#print axioms algebra

end Core
end ADM.Slice.Direct
