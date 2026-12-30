import ModularTime.Lines

/-! Unknown spectrum, unknown sampling sites. Recover both from
the observed subspace of phase patterns. The answer is invariant
under a common origin shift, rescaling and time reversal. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J K : Type*}

variable {F : Sites d → ℝ} {T : J → ℝ}
variable {G : K → ℝ} {S : J → ℝ}

def determined (F : Sites d → ℝ) (T : J → ℝ) (G : K → ℝ) (S : J → ℝ) :=
  ∃ c b : ℝ, c ≠ 0 ∧ range G = range (fun i => c*F i) ∧ ∀ t, S t = T t/c+b

def anchor (F : Sites d → ℝ) (T : J → ℝ) (i j : Sites d) (o p q : J) :=
  free (F i * delay T o p) (F i * delay T o q) (F j * delay T o p) (F j * delay T o q)

theorem blind (h : rigidFamily F T) (i j : Sites d) (o p q : J)
    (a : anchor F T i j o p q) (m : hull G S = hull F T) : determined F T G S := by
  choose e c eq using h.every o m
  obtain ⟨s,nz,fg,dur⟩ := identify F (fun i => G (e i)) (delay T o) (delay S o)
    i j p q a (fun l => ratio (eq l) o)
  refine ⟨s,S o-T o/s,nz,?_,?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨k,rfl⟩
      obtain ⟨l,b,y⟩ := h.extract o m.le k
      have rx := row a (u := F l * delay T o p) (v := F l * delay T o q)
        (by ring) (r := G k * delay S o p) (s := G k * delay S o q)
        (by rw [dur,dur];ring) (phase_iff.mp (ratio y o p)) (phase_iff.mp (ratio y o q))
      refine ⟨l,?_⟩
      have ne := (mul_ne_zero_iff.mp (Unwrap.anchor a)).2
      rw [dur] at rx
      field_simp at rx
      linarith
    rintro _ ⟨l,rfl⟩
    exact ⟨e l,fg l⟩
  intro t
  have k := dur t
  unfold delay at k
  rw [sub_div] at k
  linarith

/-- For almost every tuple of 2D or more dates, the complex span of
D sampled frequencies determines both the frequencies and the dates.
The competing list is allowed to have arbitrary cardinality. -/
theorem subspaces (simple : Function.Injective F) (i j : Sites d)
    (irr : independent (F i) (F j)) (o p q : Fin n)
    (op : o ≠ p) (oq : o ≠ q) (pq : p ≠ q) (many : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ (K : Type*) (G : K → ℝ) (S : Fin n → ℝ),
      hull G S = hull F T → determined F T G S := by
  filter_upwards [Comparison.generic simple many,Unwrap.generic irr o p q op oq pq] with T known a
  exact fun _ _ _ => blind known i j o p q a

end
end ModularTime.Comparison
