import ModularTime.EnergyLines
import ModularTime.GenericLift

/-! A competing orbit can use an arbitrary eigenbasis, degeneracies,
a different seed and its own real date for each matrix. -/
namespace ModularTime.Dates
open Set Finset Real MeasureTheory Unwrap
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} {J : Type*}
abbrev Sites (d : ℕ) := Fin (d+1)

def report (E : Sites d → ℝ) (R : Sites d → Sites d → ℂ) (t : ℝ)
    (u v : Sites d → ℂ) :=
  ∑ k : Sites d × Sites d, conj (u k.1) * cell E R t k * v k.2

structure Alternative (E : Sites d → ℝ) (R : Sites d → Sites d → ℂ) (T : J → ℝ)
    (H : Sites d → ℝ) (S : Sites d → Sites d → ℂ) (V : J → ℝ)
    (U : Sites d → Sites d → ℂ) : Prop where
  unit : ∀ j, ∑ i, conj (U j i) * U j i = 1
  orth : ∀ j k, j ≠ k → ∑ i, conj (U j i) * U k i = 0
  matchCells : ∀ j k l, report E R (T l) (U j) (U k) = cell H S (V l) (j,k)

def fixedLines (E : Sites d → ℝ) (R : Sites d → Sites d → ℂ) (T : J → ℝ) :=
  ∀ u : Sites d → ℂ, (∃ a, ∀ t, population E R u (T t) = a) ↔ ¬ several u
def aligned (U : Sites d → Sites d → ℂ) (e : Equiv.Perm (Sites d)) :=
  ∀ i, U (e i) i ≠ 0 ∧ ∀ j, j ≠ i → U (e i) j = 0

variable {E H : Sites d → ℝ} {R S : Sites d → Sites d → ℂ}
variable {T V : J → ℝ} {U : Sites d → Sites d → ℂ}

theorem Alternative.basis (A : Alternative E R T H S V U) (fits : fixedLines E R T) :
    ∃ e, aligned U e := by
  have s (j : Sites d) : ¬ several (U j) := by
    apply (fits _).mp
    refine ⟨(S j j).re,fun t => ?_⟩
    have eq : report E R (T t) (U j) (U j) = S j j := by
      rw [A.matchCells]
      simp [cell,frequency]
    unfold population sumDeriv
    simpa [report,coefficient] using congrArg Complex.re eq
  have occ (j : Sites d) : ∃ i, U j i ≠ 0 := by
    by_contra! q
    have e := A.unit j
    simp [q] at e
  choose f h using occ
  have p (j i : Sites d) (ne : i ≠ f j) : U j i = 0 := by
    by_contra a
    exact s j ⟨i,f j,ne,a,h j⟩
  have inj : Function.Injective f := by
    intro i j e
    by_contra n
    have q := A.orth i j n
    rw [sum_eq_single (f i)] at q
    · exact (mul_ne_zero (by simpa using h i : conj (U i (f i)) ≠ 0)
        (show U j (f i) ≠ 0 by rw [e];exact h j)) q
    · exact fun k _ g => by simp [p i k g]
    simp
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm,fun i => ?_⟩
  have a : f (e.symm i) = i := e.apply_symm_apply i
  exact ⟨by simpa only [a] using h (e.symm i),fun j k => p _ j (by rw [a];exact k)⟩

theorem aligned.read {e : Equiv.Perm (Sites d)} (h : aligned U e)
    (E : Sites d → ℝ) (R : Sites d → Sites d → ℂ) (t : ℝ) (i j : Sites d) :
    report E R t (U (e i)) (U (e j)) = conj (U (e i) i) * cell E R t (i,j) * U (e j) j := by
  apply sum_eq_single (i,j)
  · rintro ⟨u,v⟩ _ ne
    by_cases q : u = i
    · have k : v ≠ j := fun d => ne (Prod.ext q d)
      simp [(h j).2 _ k]
    simp [(h i).2 _ q]
  simp

end
end ModularTime.Dates
