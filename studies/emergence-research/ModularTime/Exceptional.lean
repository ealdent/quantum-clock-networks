import ModularTime.Locations

/-! If a smooth family has only finite-order time zeros, the schedules
seeing a zero at every sampled time for some member of the family
have Hausdorff dimension at most that of its parameter space. -/
namespace ModularTime.Dates
open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal
noncomputable section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {n : ℕ}

variable {F : ℕ → P × ℝ → ℝ}

def stratum (F : ℕ → P × ℝ → ℝ) (m : Fin n → ℕ) : Set (P × (Fin n → ℝ)) :=
  {x | ∀ i, F (m i) (x.1,x.2 i) = 0 ∧
    ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt (fun t => F (m i) (x.1,t)) a (x.2 i)}

theorem small (h : ∀ k, ContDiff ℝ 1 (F k)) (m : Fin n → ℕ) :
    dimH (stratum F m) ≤ finrank ℝ P := by
  apply (chart (axis F m) _ (fun x hx => regular m x h (fun i => (hx i).2))).trans
  have l := LipschitzWith.id.prodMk (LipschitzWith.const (α := P) (0:Fin n → ℝ))
  rw [← Real.dimH_univ_eq_finrank P]
  apply le_trans _ l.dimH_range_le
  apply dimH_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.1,Prod.ext rfl (funext fun i => (hx i).1.symm)⟩

def bad (F : ℕ → P × ℝ → ℝ) (D : Set P) (n : ℕ) : Set (Fin n → ℝ) :=
  {T | ∃ p ∈ D, ∀ i, F 0 (p,T i) = 0}

theorem size (D : Set P) (h : ∀ k, ContDiff ℝ 1 (F k))
    (s : ∀ p ∈ D, ∀ t, F 0 (p,t) = 0 → ∃ k, F k (p,t) = 0 ∧
      ∃ a, a ≠ 0 ∧ HasDerivAt (fun t => F k (p,t)) a t) (n : ℕ) :
    dimH (bad F D n) ≤ finrank ℝ P := by
  let f : (P × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.snd ℝ _ _
  have w : bad F D n ⊆ f '' ⋃ m : Fin n → ℕ, stratum F m := by
    rintro T ⟨p,d,e⟩
    choose m hm using fun i => s p d _ (e i)
    exact ⟨(p,T),mem_iUnion.mpr ⟨m,hm⟩,rfl⟩
  apply (dimH_mono w).trans
  apply (f.lipschitz.dimH_image_le _).trans
  rw [dimH_iUnion]
  exact iSup_le (small h)

theorem eliminate (D : Set P) (h : ∀ k, ContDiff ℝ 1 (F k))
    (d : ∀ p k t, HasDerivAt (fun x => F k (p,x)) (F (k+1) (p,t)) t)
    (v : ∀ p ∈ D, ∀ t, (∀ k, F k (p,t) = 0) → False) (lt : finrank ℝ P < n) :
    volume (bad F D n) = 0 := by
  refine null_of_fewer (size D h ?_ _) lt
  intro p hp t start
  by_contra q
  apply v p hp t
  intro k
  induction k with
  | zero => exact start
  | succ k ih =>
    by_contra ne
    exact q ⟨k,ih,_,ne,d p k t⟩

end
end ModularTime.Dates
