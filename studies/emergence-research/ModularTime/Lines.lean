import ModularTime.Constant

/-! Extract all frequency lines from their span with no condition
on the number of rival frequencies or on the rival times. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J K : Type*}

variable {F : Sites d → ℝ} {T : J → ℝ}
variable {G : K → ℝ} {S : J → ℝ}

theorem only (F : Sites d → ℝ) (T : J → ℝ) {a : Sites d → ℂ}
    (h : ¬ several a) (i : Sites d) (nz : a i ≠ 0) :
    ∑ k, a k • line F T k = a i • line F T i := by
  rw [sum_eq_single i]
  · intro k _ n
    have z : a k = 0 := by by_contra e;exact h ⟨k,i,n,e,nz⟩
    rw [z,zero_smul]
  simp

theorem rigidFamily.linear (h : rigidFamily F T) (o : J) :
    LinearIndependent ℂ (line F T) := by
  rw [Fintype.linearIndependent_iff]
  intro a e i
  have z := h a ⟨0,fun t => by rw [e];simp⟩
  by_contra nz
  rw [only F T z i nz] at e
  have r := congrFun e o
  exact mul_ne_zero nz (live F T i o) r

def hull (G : K → ℝ) (S : J → ℝ) := Submodule.span ℂ (range (line G S))

theorem rigidFamily.extract (h : rigidFamily F T) (o : J)
    (sub : hull G S ≤ hull F T) (k : K) :
    ∃ i, ∃ c : ℂ, line G S k = c • line F T i := by
  have m := sub (Submodule.subset_span (mem_range_self k))
  obtain ⟨a,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp m
  have r := h a ⟨1,fun l => by rw [e];exact radius _ _ _ _⟩
  by_cases nz : ∃ i, a i ≠ 0
  · obtain ⟨i,v⟩ := nz
    exact ⟨i,a i,e.symm.trans (only _ _ r i v)⟩
  push Not at nz
  have b : line G S k = 0 := by rw [← e];simp [nz]
  exact (live G S k o (congrFun b o)).elim

theorem rigidFamily.every (h : rigidFamily F T) (o : J)
    (m : hull G S = hull F T) (i : Sites d) :
    ∃ k, ∃ c : ℂ, line G S k = c • line F T i := by
  by_contra miss
  apply (h.linear o).notMem_span i
  have a : hull G S ≤ Submodule.span ℂ (line F T '' {i}ᶜ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    obtain ⟨j,c,v⟩ := h.extract o m.le k
    have n : j ≠ i := fun e => miss ⟨k,c,by rwa [← e]⟩
    rw [v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,n,rfl⟩)
  rw [m] at a
  exact a (Submodule.subset_span (mem_range_self i))

def delay (T : J → ℝ) (o l : J) := T l-T o

theorem ratio {i : Sites d} {k : K} {c : ℂ}
    (e : line G S k = c • line F T i) (o t : J) :
    turn (G k * delay S o t) = turn (F i * delay T o t) := by
  have z (l) : turn (G k * S l) = c * turn (F i * T l) := congrFun e l
  apply mul_left_cancel₀ (show turn (G k*S o) ≠ 0 from live _ _ _ _)
  rw [delay,delay,mul_sub,mul_sub,advance,z t,z o,mul_assoc,advance]

end
end ModularTime.Comparison
