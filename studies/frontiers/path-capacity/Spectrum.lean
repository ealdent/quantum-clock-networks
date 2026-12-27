import Frontiers.path_capacity.extensions.Values
import Frontiers.signal_information.extensions.Replacement

/-! Read positivity and entropy from a factored characteristic polynomial,
counting repeated roots with multiplicity. -/
namespace PathCode
open Real Matrix Polynomial Finset SignalInfo SignalRead
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {n : ℕ} {G : RMat (Fin n)}

theorem by_eigen (p : G.PosSemidef) (tr : G.trace = 1) :
    seriesEntropy G = ∑ i, negMulLog (p.isHermitian.eigenvalues i) := by
  rw [seriesEntropy_eq_vNEntropy p tr,vNEntropy_toComplex_eq p.isHermitian]
  simp only [negMulLog,neg_mul,Finset.sum_neg_distrib]

theorem by_roots (h : G.IsHermitian) {v : Fin n → ℝ}
    (eq : G.charpoly = ∏ i, (X - C (v i))) :
    univ.val.map h.eigenvalues = univ.val.map v := by
  have a : G.charpoly.roots = univ.val.map h.eigenvalues :=
    h.roots_charpoly_eq_eigenvalues
  rw [← a,eq,← roots_multiset_prod_X_sub_C (univ.val.map v),Multiset.map_map]
  rfl

theorem spectrum (h : G.IsHermitian) (tr : G.trace = 1) {v : Fin n → ℝ}
    (eq : G.charpoly = ∏ i, (X - C (v i))) (pos : ∀ i, 0 ≤ v i) :
    G.PosSemidef ∧ seriesEntropy G = ∑ i, negMulLog (v i) := by
  have r := by_roots h eq
  have p : G.PosSemidef := by
    apply h.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    have m : h.eigenvalues i ∈ univ.val.map h.eigenvalues :=
      Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩
    rw [r] at m
    obtain ⟨j,_,u⟩ := Multiset.mem_map.mp m
    exact (pos j).trans_eq u
  refine ⟨p,?_⟩
  rw [by_eigen p tr]
  have q := congrArg (fun s : Multiset ℝ => (s.map negMulLog).sum) r
  simp only [Multiset.map_map] at q
  exact q

end
end PathCode
