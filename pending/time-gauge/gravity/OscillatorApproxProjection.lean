import OscillatorApproxSections

/-! # Finite projections made only of averaged linear tests -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

open Classical

structure Projection where
  map : R →ₗ[ℝ] R
  finite : Cyl map
  symmetry : ∀ f g, avg (map f * g) = avg (f * map g)
  idem : ∀ f, map (map f) = map f

namespace Projection

private def rank (u v : R) : R →ₗ[ℝ] R where
  toFun x := avg (u * x) • v
  map_add' x y := by rw [mul_add,map_add,add_smul]
  map_smul' r x := by rw [mul_smul_comm,map_smul,smul_eq_mul,smul_smul]; rfl

private theorem rank_apply (u v x : R) : rank u v x = avg (u*x) • v := rfl

def empty : Projection where
  map := 0
  finite := .const 0
  symmetry f g := by simp
  idem f := by simp

private theorem enlarge (A : Projection) (f : R) :
    ∃ B : Projection, B.map f = f ∧ ∀ g, A.map g = g → B.map g = g := by
  let u := f - A.map f
  by_cases e : u = 0
  · exact ⟨A,(sub_eq_zero.mp e).symm,fun _ h => h⟩
  let s := avg (u*u)
  have ne : s ≠ 0 := (variance_pos e).ne'
  let v := s⁻¹ • u
  have a : A.map u = 0 := by rw [show u = f - A.map f from rfl,map_sub,A.idem,sub_self]
  have b : A.map v = 0 := by rw [show v = s⁻¹ • u from rfl,map_smul,a,smul_zero]
  have orth (x : R) : avg (u*A.map x) = 0 := by
    rw [←A.symmetry,a,zero_mul,map_zero]
  have r : avg (u*v) = 1 := by
    change avg (u * (s⁻¹ • u)) = _
    rw [mul_smul_comm,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ ne
  have q : avg (u*f) = s := by
    change avg (u*f) = avg (u * (f - A.map f))
    rw [mul_sub,map_sub,orth,sub_zero]
  have symm (x y : R) :
      avg ((A.map + rank u v) x * y) = avg (x * (A.map + rank u v) y) := by
    simp only [LinearMap.add_apply,rank_apply,add_mul,mul_add,map_add,A.symmetry,
      v,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,mul_comm x u]
    ring
  have idem (x : R) : (A.map + rank u v) ((A.map + rank u v) x) =
      (A.map + rank u v) x := by
    simp only [LinearMap.add_apply,rank_apply,map_add,A.idem,map_smul,b,
      orth,zero_add,r,zero_smul,add_zero,one_smul]
  refine ⟨⟨A.map + rank u v,A.finite.add (.step u (.const v)),symm,idem⟩,?_,?_⟩
  · change (A.map + rank u v) f = f
    rw [LinearMap.add_apply,rank_apply,q,show v = s⁻¹ • u from rfl,smul_inv_smul₀ ne]
    exact add_sub_cancel _ _
  · intro g hg
    change (A.map + rank u v) g = g
    have z := orth g
    rw [hg] at z
    rw [LinearMap.add_apply,hg,rank_apply,z,zero_smul,add_zero]

theorem finite_family (s : Finset R) :
    ∃ A : Projection, ∀ f ∈ s, A.map f = f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨empty,by simp⟩
  | @insert f s _ ih =>
    obtain ⟨A,h⟩ := ih
    obtain ⟨B,hb,z⟩ := enlarge A f
    refine ⟨B,fun g hg => ?_⟩
    rcases Finset.mem_insert.mp hg with rfl|e
    · exact hb
    · exact z g (h _ e)

def onto (s : Finset R) : Projection := (finite_family s).choose

theorem fixes {s : Finset R} {f : R} (h : f ∈ s) : (onto s).map f = f :=
  (finite_family s).choose_spec f h

theorem fixes_span {s : Finset R} (t : Finset R) (h : s ⊆ t) {f : R}
    (hf : f ∈ Submodule.span ℝ (s : Set R)) : (onto t).map f = f := by
  induction hf using Submodule.span_induction with
  | mem _ hq => exact fixes (h hq)
  | zero => exact map_zero _
  | add _ _ _ _ ih ik => rw [map_add,ih,ik]
  | smul _ _ _ ih => rw [map_smul,ih]

theorem eventually_fixes (W : Submodule ℝ R) [FiniteDimensional ℝ W] :
    ∀ᶠ s : Finset R in atTop, ∀ f ∈ W, (onto s).map f = f := by
  obtain ⟨s,hs⟩ := (Submodule.fg_iff_finiteDimensional W).mpr inferInstance
  filter_upwards [eventually_ge_atTop s] with t ht f hf
  exact fixes_span t ht (hs.symm ▸ hf)

#print axioms finite_family
#print axioms eventually_fixes
end Projection
end ADM.Quantum.HalfFock.Oscillator.Approx
