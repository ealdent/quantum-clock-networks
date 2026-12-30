import ModularTime.OneSide

/-! Bounded phase accumulation admits a linear inverse estimate.
Almost every tuple of at least twice as many dates as visible lines
suffices, with no restriction on the number of competing lines. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {n d : ℕ} {F : Sites d → ℝ}
  {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem generic_sharp (simple : Function.Injective F) (w : Sites d)
    (big : ∀ i, |F i| ≤ |F w|) (many : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, sharp F T w := by
  have h : Function.Injective (offsetList F w) := by
    intro i j e
    exact simple (sub_left_inj.mp e)
  have s (i j) : -offsetList F w j = offsetList F w i → offsetList F w i = 0 := by
    intro e
    unfold offsetList at *
    have a := abs_le.mp (big i)
    have b := abs_le.mp (big j)
    rcases le_total 0 (F w) with z|z
    · rw [abs_of_nonneg z] at a b
      linarith
    rw [abs_of_nonpos z] at a b
    linarith
  filter_upwards [reality _ h s (n := n) (by simpa [Sites] using many)] with T q
  intro v m j k
  obtain ⟨a,e⟩ := shifted m
  have u := q a (fun i => by rw [doubled,e];simp)
  have single (i : Fin n) : (v i:ℂ) = a w := by
    rw [← e,dot_apply,sum_eq_single w]
    · simp [character,offsetList,turn,phase]
    · intro l _ ne
      rw [u l (sub_ne_zero.mpr (simple.ne ne)),zero_mul]
    simp
  exact Complex.ofReal_injective ((single j).trans (single k).symm)

theorem stability (spectrum : range F = insert 0 μ.support)
    (simple : Function.Injective F) (i j : Sites d)
    (irr : independent (F i) (F j)) (o p q : Fin n)
    (op : o ≠ p) (oq : o ≠ q) (pq : p ≠ q) (many : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ (K : Set ℝ) (W : Set (Fin n → ℝ)), IsCompact K → IsCompact W →
      (∀ S ∈ W, S o = T o ∧ S p = T p) →
      ∃ C : ℝ, 0 < C ∧ ∀ S ∈ W, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        (∀ᵐ x ∂ν, x ∈ K) → ‖S-T‖ ≤ C*‖kernel ν S-kernel μ T‖ := by
  obtain ⟨w,_,m⟩ := exists_max_image univ (fun k => |F k|) ⟨i,mem_univ _⟩
  have b : ∀ k, |F k| ≤ |F w| := fun k => m k (mem_univ _)
  have nz : F w ≠ 0 := by
    intro e
    have z : F i = 0 := abs_nonpos_iff.mp (by simpa [e] using b i)
    have no := (irr 1 0 (by simp [z])).1
    omega
  filter_upwards [Comparison.generic simple many,Unwrap.generic irr o p q op oq pq,
    generic_moving F many,generic_sharp simple w b many] with T h a l y
  intro K W k u fixed
  exact windowed spectrum h a l y nz k u fixed

end
end ModularTime.Comparison
