import Formal.ClockOverlapSeparation

/-! The individual terms may have matrix elements between valid
and invalid words. Only the compression to valid lines is diagonal.
Every measurement with this support has the incoherent expectation. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

open MatrixTest Finset ComplexConjugate Classical
variable [NeZero m]
abbrev WaveOn (n m : ℕ) := Line n m → ℂ

def mean (A : Op (Line n m)) (f : WaveOn n m) :=
  ∑ s, ∑ t, conj (f s) * A s t * f t

def Supported (f : WaveOn n m) := ∀ s, ¬ Valid s → f s = 0

theorem dephase {A : Op (Line n m)} (k : Sparse A) {f : WaveOn n m}
    (v : Supported f) : mean A f = ∑ s, (Complex.normSq (f s) : ℂ) * A s s := by
  apply sum_congr rfl
  intro s _
  rw [sum_eq_single s]
  · rw [Complex.normSq_eq_conj_mul_self]
    ring
  · intro t _ ne
    by_cases a : Valid s
    · by_cases b : Valid t
      · rw [k s t a b (Ne.symm ne)]
        ring
      · rw [v t b]; ring
    · simp [v s a]
  · simp

theorem invisible {A : Op (Line n m)} (k : Sparse A) {f g : WaveOn n m}
    (v : Supported f) (u : Supported g)
    (eq : ∀ s, Complex.normSq (f s) = Complex.normSq (g s)) :
    mean A f = mean A g := by
  rw [dephase k v,dephase k u]
  simp only [eq]

/-- A two-pattern exchange on the selected banks, tensored with
identity elsewhere. No omitted bank is read by the local matrix. -/
def element (S : Finset (Fin m)) (s t x y : Line n m) : ℂ :=
  if Outside S x y ∧ (∀ j ∈ S, x j = s j) ∧ (∀ j ∈ S, y j = t j) then 1 else 0

def exchangeTest (S : Finset (Fin m)) (s t : Line n m) : Op (Line n m) :=
  fun x y => element S s t x y + element S t s x y

omit [NeZero m] in
theorem element_support (S : Finset (Fin m)) (s t : Line n m) :
    Hermitian (exchangeTest S s t) ∧ OnBanks S (exchangeTest S s t) := by
  constructor
  · intro x y
    have a : Outside S x y ↔ Outside S y x :=
      ⟨fun k i b => (k i b).symm,fun k i b => (k i b).symm⟩
    have p (u v : Line n m) : element S u v x y = conj (element S v u y x) := by
      simp only [element,apply_ite,map_one,map_zero,a,and_comm]
      split_ifs <;> rfl
    rw [exchangeTest,exchangeTest,p,p t s,map_add,add_comm]
  · intro x y p
    by_contra u
    simp [exchangeTest,element,u] at p

omit [NeZero m] in
theorem element_entry {S : Finset (Fin m)} {s t : Line n m}
    (d : s ≠ t) (e : Outside S s t) : exchangeTest S s t s t = 1 := by
  have u : ¬ (∀ j ∈ S, s j = t j) := by
    intro k
    exact d (funext fun j => if l : j ∈ S then k j l else e j l)
  simp [exchangeTest,element,e,u]

theorem enough {S : Finset (Fin m)} {s t : Line n m} (a : Valid s) (b : Valid t)
    (d : s ≠ t) (e : Outside S s t) :
    ∃ A : Op (Line n m), Hermitian A ∧ OnBanks S A ∧ ¬ Sparse A := by
  obtain ⟨u,v⟩ := element_support S s t
  exact ⟨_,u,v,fun k => one_ne_zero ((element_entry d e).symm.trans (k s t a b d))⟩

end ClockNetwork.Overlap.Stack
