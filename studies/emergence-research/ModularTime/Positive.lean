import ModularTime.FourierPanel

/-! Pairwise overlaps up to an arbitrary common additive offset suffice.
Only the true spectrum must be finite. The other measure is arbitrary. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J K : Type*}

open Filter
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {F : Sites d → ℝ}

theorem detect [Fintype J] {G : K → ℝ} (h : range G = insert 0 μ.support)
    (S : J → ℝ) (b : ℂ) : detects (table μ S b) G S := by
  intro a
  have z : wave 0 S a = ∑ i, a i := by simp [wave,turn,phase]
  have m : (∀ k, wave (G k) S a = 0) ↔ ∀ x ∈ range G, wave x S a = 0 := by
    constructor
    · rintro v _ ⟨k,rfl⟩
      exact v k
    exact fun v k => v _ (mem_range_self k)
  rw [m,h,Set.forall_mem_insert,z]
  refine and_congr_right fun e => ?_
  unfold table
  rw [offset _ _ e,silent]

def scaled (F : Sites d → ℝ) (T : J → ℝ) (ν : Measure ℝ) (S : J → ℝ) :=
  ∃ c b : ℝ, c ≠ 0 ∧ insert 0 ν.support = range (fun i => c*F i) ∧ ∀ t, S t = T t/c+b

theorem reveal [Fintype J] {T S : J → ℝ} (h : rigidFamily F T)
    (i j : Sites d) (o p q : J) (a : anchor F T i j o p q)
    (spectrum : range F = insert 0 μ.support) {r s : ℂ}
    (obs : table μ T r = table ν S s) :
    scaled F T ν S := by
  let G : ↥(insert (0:ℝ) ν.support) → ℝ := Subtype.val
  have e : range G = insert 0 ν.support := by
    ext x
    exact ⟨by rintro ⟨k,rfl⟩;exact k.property,fun u => ⟨⟨x,u⟩,rfl⟩⟩
  have f := detect spectrum T r
  rw [obs] at f
  obtain ⟨c,b,nz,w,z⟩ := blind h i j o p q a (same f (detect e S s))
  exact ⟨c,b,nz,e.symm.trans w,z⟩

/-- Almost every 2D samples, with the alternative spectral measure,
times and offset all quantified *after* sampling. -/
theorem overlaps (spectrum : range F = insert 0 μ.support) (simple : Function.Injective F)
    (i j : Sites d) (irr : independent (F i) (F j)) (o p q : Fin n)
    (op : o ≠ p) (oq : o ≠ q) (pq : p ≠ q) (many : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (S : Fin n → ℝ) (r s : ℂ),
    table μ T r = table ν S s → scaled F T ν S := by
  filter_upwards [Comparison.generic simple many,Unwrap.generic irr o p q op oq pq] with T known a
  intro ν _ S r s e
  exact reveal known i j o p q a spectrum e

end
end ModularTime.Comparison
