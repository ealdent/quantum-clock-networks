import GowdySpectrumOccupation

/-!
# Exact imposition of the spatial constraint

The residual momentum is the frequency-weighted difference of the two
circular occupations. Every zero-momentum occupation survives, and any
other occupation is orthogonal to the fixed space.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

namespace Occupation

def momentum (w : Pattern) := ∑ i ∈ w.support, Circular.charge (w i) * freq i

theorem phase_sum (s : Finset ℕ) (a : ℕ → ℝ) :
    (∏ i ∈ s, phase (a i)) = phase (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,phase_zero]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,phase_add,ih]

theorem shift_vector (w : Pattern) (δ : ℝ) :
    shift δ (vector w) = phase (momentum w * δ) • vector w := by
  apply Product.ext_ket
  intro f
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range w.support
  let v := Position₂.rotated (angles δ) (word w)
  let K := max N (max (level f) (max (level v) (level (word w))))
  have hf (i) (hi : K ≤ i) := after_level f i (by unfold K at hi; omega)
  have hv (i) (hi : K ≤ i) := after_level v i (by unfold K at hi; omega)
  have hw (i) (hi : K ≤ i) := after_level (word w) i (by unfold K at hi; omega)
  rw [vector,shift_ket,inner_smul_right,inner_ket f v hf hv,inner_ket _ _ hf hw]
  have e (i : ℕ) : v.val i = phase (Circular.charge (w i) * (freq i * δ)) • (word w).val i :=
    Circular.rotate (w i) (angles δ i)
  simp only [e,inner_smul_right]
  rw [Finset.prod_mul_distrib,phase_sum]
  congr 2
  rw [momentum,Finset.sum_mul]
  simp only [← mul_assoc]
  symm
  refine Finset.sum_subset (hN.trans (Finset.range_mono (show N ≤ K from le_max_left _ _))) ?_
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi]
  simp [Circular.charge]

theorem vanishes (w : Pattern) (h : momentum w ≠ 0) (x : fixed) :
    ⟪vector w,x.val⟫_ℂ = 0 := by
  let δ := Real.pi / momentum w
  have e := (shift δ).inner_map_map (vector w) x.val
  rw [x.property δ,shift_vector,show momentum w * δ = Real.pi from mul_div_cancel₀ _ h,
    phase,Complex.exp_pi_mul_I,inner_smul_left,map_neg,map_one,neg_one_mul] at e
  linear_combination (-1/2:ℂ) * e

theorem fixed_iff (w : Pattern) : vector w ∈ fixed ↔ momentum w = 0 := by
  constructor
  · intro hw
    by_contra h
    have he : ⟪vector w,vector w⟫_ℂ = 0 := vanishes w h ⟨_,hw⟩
    classical
    rw [orthonormal_iff_ite.mp orthonormal,if_pos rfl] at he
    exact one_ne_zero he
  · intro h δ
    rw [shift_vector,h,zero_mul,phase_zero,one_smul]

abbrev Balanced := {w : Pattern // momentum w = 0}

def empty : Balanced := ⟨0,by simp [momentum]⟩

def ket0 (w : Balanced) : fixed := ⟨vector w.val,(fixed_iff _).mpr w.property⟩

theorem empty_ket : ket0 empty = Physical.vacuum := Subtype.ext zero

theorem fixed_orthonormal : Orthonormal ℂ ket0 := by
  classical
  rw [orthonormal_iff_ite]
  intro w z
  change ⟪vector w.val,vector z.val⟫_ℂ = _
  simp only [orthonormal_iff_ite.mp orthonormal,Subtype.val_inj]

theorem fixed_total : (Submodule.span ℂ (Set.range ket0))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change x.val = (0 : Sector)
  apply ext
  intro w
  rw [inner_zero_right]
  by_cases h : momentum w = 0
  · exact (Submodule.mem_orthogonal _ _).mp hx (ket0 ⟨w,h⟩) (Submodule.subset_span ⟨_,rfl⟩)
  exact vanishes w h x

def fixedBasis : HilbertBasis Balanced ℂ (↥fixed) :=
  HilbertBasis.mkOfOrthogonalEqBot fixed_orthonormal fixed_total

theorem fixedBasis_apply (w : Balanced) : fixedBasis w = ket0 w :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot fixed_orthonormal fixed_total) w

#print axioms shift_vector
#print axioms fixed_iff
#print axioms fixed_total
#print axioms fixedBasis_apply
end Occupation
end ADM.Gowdy.Operator.Spectrum
