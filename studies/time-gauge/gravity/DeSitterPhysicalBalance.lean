import DeSitterPhysicalFixed
import GowdySpectrumBalance

/-! # Physical basis of tensor occupations with zero three-momentum

Two opposite circular excitations at different sites can balance. Only
the total three-vector is constrained. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Operator.Spectrum Product
open Operator.Spectrum.Occupation (Pattern vector word)

def weight (w : Pattern) (i : ℕ) : ℤ := ((w i).1:ℤ) - (w i).2

theorem rotate_vector (w : Pattern) (a : ℕ → ℝ) :
    Physical.rotate a (vector w) =
      Weyl.phase (∑ i ∈ w.support, Circular.charge (w i) * a i) • vector w := by
  apply Product.ext_ket
  intro f
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range w.support
  let v := Position₂.rotated a (word w)
  let K := max N (max (level f) (max (level v) (level (word w))))
  have hf (i) (hi : K ≤ i) := after_level f i (by unfold K at hi; omega)
  have hv (i) (hi : K ≤ i) := after_level v i (by unfold K at hi; omega)
  have hw (i) (hi : K ≤ i) := after_level (word w) i (by unfold K at hi; omega)
  rw [vector,Physical.rotate_ket,inner_smul_right,inner_ket f v hf hv,inner_ket _ _ hf hw]
  have he (i : ℕ) : v.val i = Weyl.phase (Circular.charge (w i) * a i) • (word w).val i :=
    Circular.rotate (w i) (a i)
  simp only [he,inner_smul_right]
  rw [Finset.prod_mul_distrib,Occupation.phase_sum]
  congr 2
  symm
  refine Finset.sum_subset (hN.trans (Finset.range_mono (show N ≤ K from le_max_left _ _))) ?_
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi]
  simp [Circular.charge]

variable (e : Catalog)

def momentum (w : Pattern) : LatticeTT.Lattice :=
  fun j => ∑ i ∈ w.support, weight w i * (e i).1.val j

theorem dot_momentum (w : Pattern) (x : Point) :
    LocalHessian.phase (momentum e w) x =
      ∑ i ∈ w.support, Circular.charge (w i) * angles e x i := by
  simp only [LocalHessian.phase,momentum,weight,Int.cast_sum,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [angles,LocalHessian.phase,Circular.charge,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem shift_vector (w : Pattern) (x : Point) :
    shift e x (vector w) = Weyl.phase (LocalHessian.phase (momentum e w) x) • vector w := by
  rw [shift,dot_momentum,rotate_vector]

theorem detects {p : LatticeTT.Lattice} (h : p ≠ 0) :
    ∃ u : Point, LocalHessian.phase p u = π := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  change p j ≠ 0 at hj
  refine ⟨Pi.single j (π / p j),?_⟩
  simp [LocalHessian.phase,Pi.single_apply,mul_ite]
  exact mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hj)

theorem vanishes (w : Pattern) (h : momentum e w ≠ 0) (x : fixed e) :
    ⟪vector w,x.val⟫_ℂ = 0 := by
  obtain ⟨u,hu⟩ := detects h
  have he := (shift e u).inner_map_map (vector w) x.val
  rw [x.property u,shift_vector,hu,Weyl.phase,Complex.exp_pi_mul_I,inner_smul_left,
    map_neg,map_one,neg_one_mul] at he
  linear_combination (-1/2:ℂ) * he

theorem vector_iff (w : Pattern) : vector w ∈ fixed e ↔ momentum e w = 0 := by
  constructor
  · intro hw
    by_contra h
    have he : ⟪vector w,vector w⟫_ℂ = 0 := vanishes e w h ⟨_,hw⟩
    classical
    rw [orthonormal_iff_ite.mp Occupation.orthonormal,if_pos rfl] at he
    exact one_ne_zero he
  · intro h u
    rw [shift_vector,h,show LocalHessian.phase 0 u = 0 by simp [LocalHessian.phase],
      Weyl.phase_zero,one_smul]

abbrev Balanced := {w : Pattern // momentum e w = 0}

def ket (w : Balanced e) : fixed e := ⟨vector w.val,(vector_iff e _).mpr w.property⟩

theorem orthonormal : Orthonormal ℂ (ket e) := by
  classical
  rw [orthonormal_iff_ite]
  intro w z
  change ⟪vector w.val,vector z.val⟫_ℂ = _
  simp only [orthonormal_iff_ite.mp Occupation.orthonormal,Subtype.val_inj]

theorem total : (Submodule.span ℂ (Set.range (ket e)))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change x.val = (0 : Space)
  apply Occupation.ext
  intro w
  rw [inner_zero_right]
  by_cases h : momentum e w = 0
  · exact (Submodule.mem_orthogonal _ _).mp hx (ket e ⟨w,h⟩) (Submodule.subset_span ⟨_,rfl⟩)
  exact vanishes e w h x

def basis : HilbertBasis (Balanced e) ℂ (↥(fixed e)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal e) (total e)

theorem basis_apply (w : Balanced e) : basis e w = ket e w :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal e) (total e)) w

#print axioms rotate_vector
#print axioms dot_momentum
#print axioms shift_vector
#print axioms vector_iff
#print axioms basis_apply

end ADM.Quantum.HJ.Flow.DeSitter.Torus
