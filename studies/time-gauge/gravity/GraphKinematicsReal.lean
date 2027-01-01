import GraphKinematicsDual
import ParityCayleyBase

/-! # Extend a compatible set of real vectors to a conjugation -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

open scoped ComplexConjugate
namespace RealForm
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


def Compatible (S : Set E) : Prop := ∀ x ∈ S, ∀ y ∈ S, (⟪x,y⟫_ℂ).im = 0

theorem enlarge {R : Set E} (h : Compatible R) :
    ∃ S : Set E, R ⊆ S ∧ ∀ x, x ∈ S ↔ ∀ y ∈ S, (⟪x,y⟫_ℂ).im = 0 := by
  have hs : ∃ S, R ⊆ S ∧ Maximal (fun S => S ∈ {U | Compatible U}) S := by
    apply zorn_subset_nonempty _ _ R h
    intro c hc hch _
    refine ⟨⋃₀ c,?_,fun _ hu => Set.subset_sUnion_of_mem hu⟩
    intro x hx y hy
    obtain ⟨X,hX,hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨Y,hY,hy⟩ := Set.mem_sUnion.mp hy
    rcases hch.total hX hY with h'|h'
    · exact (show Compatible Y from hc hY) x (h' hx) y hy
    · exact (show Compatible X from hc hX) x hx y (h' hy)
  obtain ⟨S,hs,hh⟩ := hs
  have he : Compatible S := hh.1
  refine ⟨S,hs,fun x => ⟨he x,fun hx => ?_⟩⟩
  have hu : Compatible (insert x S) := by
    rintro y (rfl|hy) z (rfl|hz)
    · exact Complex.conj_eq_iff_im.mp (inner_conj_symm _ _)
    · exact hx z hz
    · rw [←inner_conj_symm,Complex.conj_im,hx _ hy,neg_zero]
    · exact he _ hy _ hz
  exact hh.2 hu (Set.subset_insert x S) (Set.mem_insert _ _)

theorem real_subspace {R : Set E} (h : Compatible R) :
    ∃ L : Submodule ℝ E, R ⊆ L ∧ IsClosed (L : Set E) ∧
      ∀ x, x ∈ L ↔ ∀ y ∈ L, (⟪x,y⟫_ℂ).im = 0 := by
  obtain ⟨S,hs,hh⟩ := enlarge h
  let L : Submodule ℝ E :=
    { carrier := S
      zero_mem' := (hh _).mpr (by intros; simp)
      add_mem' := by
        intro x y hx hy
        apply (hh _).mpr
        intro z hz
        rw [inner_add_left,Complex.add_im,(hh x).mp hx z hz,(hh y).mp hy z hz,add_zero]
      smul_mem' := by
        intro c x hx
        apply (hh _).mpr
        intro z hz
        rw [←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
          Complex.mul_im,Complex.ofReal_im,(hh x).mp hx z hz,mul_zero,zero_mul,add_zero] }
  refine ⟨L,hs,?_,hh⟩
  have he : (L : Set E) = ⋂ y : S, {x | (⟪x,y.val⟫_ℂ).im = 0} := by
    ext x
    simp only [Set.mem_iInter,Set.mem_setOf_eq,Subtype.forall]
    exact hh x
  rw [he]
  exact isClosed_iInter (fun y => isClosed_eq
    (Complex.continuous_im.comp (continuous_id.inner continuous_const)) continuous_const)

end RealForm
#print axioms RealForm.enlarge
#print axioms RealForm.real_subspace
end ADM.GraphKinematics
