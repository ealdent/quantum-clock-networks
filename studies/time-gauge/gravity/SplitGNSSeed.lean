import SplitGNSBase

/-! # Isometric copies of the original space and minimality -/
noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- The copy of the original Hilbert space indexed by a smooth lapse. -/
def η (f : R) : Space →ₗᵢ[ℂ] K :=
  (pack.comp (Finsupp.lsingle f)).isometryOfInner (by
    intro x y
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,inner_pack,form_single]
    simp [variance])

theorem inner_η (f g : R) (x y : Space) :
    ⟪η f x,η g y⟫_ℂ = (Real.exp (-variance (g-f) / 2) : ℂ) * ⟪x,y⟫_ℂ :=
  (inner_pack _ _).trans (form_single f g x y)

theorem pack_sum (u : Family) : pack u = ∑ f ∈ u.support, η f (u f) := by
  have hu : (∑ f ∈ u.support, Finsupp.single f (u f)) = u := Finsupp.sum_single u
  nth_rw 1 [←hu]
  rw [map_sum]
  rfl

theorem dense : Dense (↑(Submodule.span ℂ {z : K | ∃ f x, η f x = z}) : Set K) := by
  intro z
  refine closure_mono ?_ (pack_dense z)
  rintro _ ⟨u,rfl⟩
  rw [pack_sum]
  exact Submodule.sum_mem _ (fun f _ => Submodule.subset_span ⟨f,u f,rfl⟩)

/-- A closed property preserved by addition can be checked on the copies. -/
theorem induction_on {P : K → Prop} (z : K) (hclosed : IsClosed {w | P w})
    (hη : ∀ f x, P (η f x)) (hadd : ∀ a b, P a → P b → P (a+b)) : P z := by
  refine pack_dense.induction_on z hclosed fun u => ?_
  rw [pack_sum]
  exact sum_induction _ P hadd (by simpa only [map_zero] using hη 0 0) (fun f _ => hη f _)

#print axioms η
#print axioms inner_η
#print axioms pack_sum
#print axioms dense
#print axioms induction_on
end ADM.Split.Finite.GNS
