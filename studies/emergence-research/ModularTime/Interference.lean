import ModularTime.Spectroscopy

/-! The Hilbert-Schmidt overlap table of a finite signal rotating
under an arbitrary fixed Hamiltonian. No distinct-gap condition. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J K : Type*}

open scoped NNReal
variable {k : ℕ}
variable (E : Sites k → ℝ) (R : Sites k → Sites k → ℂ)

def atom (p : Sites k × Sites k) : Measure ℝ :=
  ‖R p.1 p.2‖₊^2 • Measure.dirac (gap E p.1 p.2)
def lines : Measure ℝ := ∑ p, atom E R p

instance finite_atom (p : Sites k × Sites k) : IsFiniteMeasure (atom E R p) := by
  unfold atom
  infer_instance
instance finite_lines : IsFiniteMeasure (lines E R) := by
  unfold lines
  infer_instance

def overlap (T : J → ℝ) (i j : J) :=
  ∑ p, cell E R (T i) p * conj (cell E R (T j) p)

theorem born (T : J → ℝ) : table (lines E R) T 0 = overlap E R T := by
  funext i j
  rw [table,sub_zero,kernel,lines,integral_finset_sum_measure (fun p _ => beat_ok (atom E R p) T i j)]
  unfold overlap
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  rw [atom,integral_smul_nnreal_measure,integral_dirac,beat,cell_turn,cell_turn,map_mul]
  rw [NNReal.smul_def,NNReal.coe_pow,coe_nnnorm,Complex.real_smul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

def gaps : Set ℝ := (fun p : Sites k × Sites k => gap E p.1 p.2) '' {p | R p.1 p.2 ≠ 0}

theorem spectrum : (lines E R).support = gaps E R := by
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed
      (((Set.toFinite {p : Sites k × Sites k | R p.1 p.2 ≠ 0}).image _).isClosed)
    change (lines E R) (gaps E R)ᶜ = 0
    rw [lines,Measure.finset_sum_apply]
    apply sum_eq_zero
    intro p _
    rw [atom,Measure.smul_apply]
    by_cases ne : R p.1 p.2 = 0
    · simp [ne]
    have m : gap E p.1 p.2 ∈ gaps E R := ⟨p,ne,rfl⟩
    rw [Measure.dirac_apply' _ (by exact
      (((Set.toFinite {p : Sites k × Sites k | R p.1 p.2 ≠ 0}).image
        (fun t => gap E t.1 t.2)).isClosed.measurableSet.compl))]
    rw [Set.indicator_of_notMem (by exact not_not.mpr m),smul_zero]
  rintro _ ⟨p,ne,rfl⟩
  by_contra k
  have e := empty_atom k
  rw [lines,Measure.finset_sum_apply] at e
  have f := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => zero_le _)).mp e p
    (mem_univ _)
  rw [atom,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)] at f
  simp only [Set.mem_setOf_eq] at ne
  simp [ne] at f

/-- The observed array on the left can be actual Hilbert-Schmidt
overlaps (offset zero) or their differences from a diagonal entry.
Dimension, regular spacing and ordering of the rival are unspecified. -/
theorem quantum {F : Sites d → ℝ} (support : range F = insert 0 (gaps E R))
    (simple : Function.Injective F) (i j : Sites d) (irr : independent (F i) (F j))
    (o p q : Fin n) (op : o ≠ p) (oq : o ≠ q) (pq : p ≠ q) (many : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (S : Fin n → ℝ) (r s : ℂ),
    (fun i j => overlap E R T i j - r) = table ν S s → recovered (lines E R) F T ν S := by
  rw [← spectrum E R] at support
  filter_upwards [spectroscopy support simple i j irr o p q op oq pq many] with T h
  intro ν _ S r s obs
  refine h ν S r s ?_
  rw [← obs,← born]
  funext a b
  simp [table]

end
end ModularTime.Comparison
