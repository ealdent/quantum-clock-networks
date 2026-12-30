import ModularTime.Positive

/-! Isolate each nonzero spectral line. A common additive offset
only makes the zero-frequency mass unidentifiable. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J K : Type*}
open Filter
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {F : Sites d → ℝ}

variable [Fintype J] {T S : J → ℝ}

theorem testLine (h : rigidFamily F T) (o : J) (i : Sites d) :
    ∃ a, wave (F i) T a ≠ 0 ∧ ∀ j, j ≠ i → wave (F j) T a = 0 := by
  have k := (h.linear o).notMem_span i
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at k
  push Not at k
  obtain ⟨φ,u,v⟩ := k
  refine ⟨fun r => φ (Pi.basisFun ℂ J r),?_,?_⟩
  · rw [expand] at v
    exact v
  intro j ne
  have z := (Submodule.mem_dualAnnihilator _).mp u (line F T j)
    (Submodule.subset_span ⟨j,ne,rfl⟩)
  rw [expand] at z
  exact z

theorem read_mass {a : J → ℂ} (zero : ∑ j, a j = 0) (r : ℂ)
    (α : ℝ) (only : ∀ β ∈ μ.support, β ≠ α → wave β T a = 0) :
    quad (table μ T r) a = ↑(μ.real {α} * ‖wave α T a‖^2) := by
  unfold table
  rw [offset _ _ zero,identity]
  congr 1
  rw [← smul_eq_mul,← integral_indicator_const _ (measurableSet_singleton α)]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae (μ := μ)] with β h
  by_cases e : β = α
  · simp [e]
  simp [e,only β h e]

theorem retime {c b : ℝ} (h : c ≠ 0) (k : ∀ t, S t = T t / c + b)
    (a : J → ℂ) (x : ℝ) : ‖wave (c*x) S a‖ = ‖wave x T a‖ := by
  have e : wave (c*x) S a = wave x T a * turn (c*x*b) := by
    rw [wave,wave,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [k,show c*x*(T i/c+b) = x*T i+c*x*b by field_simp]
    simp only [turn,mul_add,phase_add,mul_assoc]
  rw [e,norm_mul,turn,modulus,mul_one]

theorem weights (spectrum : range F = insert 0 μ.support)
    (h : rigidFamily F T) (o : J) {r s : ℂ} (obs : table μ T r = table ν S s)
    {c b : ℝ} (nz : c ≠ 0) (other : insert 0 ν.support = range (fun i => c*F i))
    (times : ∀ t, S t = T t/c+b) (i : Sites d) (nonzero : F i ≠ 0) :
    μ {F i} = ν {c*F i} := by
  obtain ⟨a,v,k⟩ := testLine h o i
  have zero : ∑ j, a j = 0 := by
    obtain ⟨j,t⟩ := (show 0 ∈ range F by rw [spectrum];exact Set.mem_insert _ _)
    simpa [wave,t,turn,phase] using k j (by rintro rfl;exact nonzero t)
  have m : ∀ x ∈ μ.support, x ≠ F i → wave x T a = 0 := by
    intro x hx n
    obtain ⟨j,rfl⟩ := (show x ∈ range F by rw [spectrum];exact Or.inr hx)
    exact k j (by rintro rfl;exact n rfl)
  have l : ∀ x ∈ ν.support, x ≠ c*F i → wave x S a = 0 := by
    intro x hx n
    obtain ⟨j,rfl⟩ := (show x ∈ range (fun j => c*F j) by rw [← other];exact Or.inr hx)
    rw [← norm_eq_zero,retime nz times,k j (by rintro rfl;exact n rfl),norm_zero]
  have e := read_mass zero r (F i) m
  rw [obs,read_mass zero s _ l,retime nz times,Complex.ofReal_inj] at e
  have t := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr v)) e
  exact (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp t.symm

end
end ModularTime.Comparison
