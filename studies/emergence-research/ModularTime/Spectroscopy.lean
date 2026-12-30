import ModularTime.Weights

/-! A finite-data inverse theorem with an unrestricted rival positive
spectral measure. The zero line is retained as a coordinate but its
mass is not inferred in the presence of a free offset. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J K : Type*}
open Filter
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {F : Sites d → ℝ}

def recovered (μ : Measure ℝ) (F : Sites d → ℝ) (T : J → ℝ)
    (ν : Measure ℝ) (S : J → ℝ) :=
  ∃ c b : ℝ, c ≠ 0 ∧ insert 0 ν.support = range (fun i => c*F i) ∧
    (∀ t, S t = T t/c+b) ∧ ∀ x : ℝ, x ≠ 0 → μ {x} = ν {c*x}

omit [IsFiniteMeasure μ] in
theorem empty_atom {x : ℝ} (u : x ∉ μ.support) : μ {x} = 0 := by
  apply measure_mono_null (t := μ.supportᶜ) (singleton_subset_iff.mpr u)
  exact Measure.support_mem_ae

theorem all_atoms [Fintype J] {T S : J → ℝ} (spectrum : range F = insert 0 μ.support)
    (h : rigidFamily F T) (o : J) {r s : ℂ} (obs : table μ T r = table ν S s)
    (model : scaled F T ν S) : recovered μ F T ν S := by
  obtain ⟨c,b,nz,other,times⟩ := model
  refine ⟨c,b,nz,other,times,fun x hx => ?_⟩
  by_cases u : x ∈ range F
  · obtain ⟨i,rfl⟩ := u
    exact weights spectrum h o obs nz other times i hx
  have a : x ∉ μ.support := fun g => u (by rw [spectrum];exact Or.inr g)
  have w : c*x ∉ ν.support := by
    intro v
    obtain ⟨i,k⟩ := (show c*x ∈ range (fun i => c*F i) by rw [← other]; exact Or.inr v)
    exact u ⟨i,mul_left_cancel₀ nz k⟩
  rw [empty_atom a,empty_atom w]

/-- Recover all relative durations and all nonconstant spectral
weights from a table with neither time stamps nor an assigned order.
An exact identity of sampled arrays is the only fit assumption. -/
theorem spectroscopy (spectrum : range F = insert 0 μ.support) (simple : Function.Injective F)
    (i j : Sites d) (irr : independent (F i) (F j)) (o p q : Fin n)
    (op : o ≠ p) (oq : o ≠ q) (pq : p ≠ q) (many : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (S : Fin n → ℝ) (r s : ℂ),
    table μ T r = table ν S s → recovered μ F T ν S := by
  filter_upwards [Comparison.generic simple many,
    overlaps spectrum simple i j irr o p q op oq pq many] with T known bound
  intro ν _ S r s e
  exact all_atoms spectrum known o e (bound ν S r s e)

end
end ModularTime.Comparison
