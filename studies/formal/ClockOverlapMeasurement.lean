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

/-- A two-pattern exchange on the other banks, tensored with identity
at i. The omitted bank is never used in the local matrix. -/
def element (i : Fin m) (s t x y : Line n m) : ℂ :=
  if x i = y i ∧ (∀ j, j ≠ i → x j = s j) ∧ (∀ j, j ≠ i → y j = t j) then 1 else 0

def exchangeTest (i : Fin m) (s t : Line n m) : Op (Line n m) :=
  fun x y => element i s t x y + element i t s x y

omit [NeZero m] in
theorem element_support (i : Fin m) (s t : Line n m) :
    Hermitian (exchangeTest i s t) ∧ OnBanks ({i}ᶜ : Finset (Fin m)) (exchangeTest i s t) := by
  constructor
  · intro x y
    have p (u v : Line n m) : element i u v x y = conj (element i v u y x) := by
      simp only [element,apply_ite,map_one,map_zero]
      rw [eq_comm (a := x i)]
      simp only [and_comm]
      split_ifs <;> rfl
    rw [exchangeTest,exchangeTest,p,p t s,map_add,add_comm]
  · intro x y p j hj
    have e : j = i := by simpa using hj
    rw [e]
    by_contra u
    simp [exchangeTest,element,u] at p

omit [NeZero m] in
theorem element_entry (i : Fin m) {s t : Line n m} (d : s ≠ t) (e : s i = t i) :
    exchangeTest i s t s t = 1 := by
  have u : ¬ (∀ j, j ≠ i → s j = t j) := by
    intro k
    exact d (funext fun j => if l : j = i then l ▸ e else k j l)
  simp [exchangeTest,element,e,u]

theorem enough (h : 2 ≤ n) (l : 2 ≤ m) (i : Fin m) {x : Word n} (g : Good x.flags) :
    ∃ A : Op (Line n m), Hermitian A ∧ OnBanks ({i}ᶜ : Finset (Fin m)) A ∧ ¬ Sparse A := by
  obtain ⟨s,t,a,b,d,e,f,_⟩ := sharp h l i g
  obtain ⟨u,v⟩ := element_support i s t
  exact ⟨_,u,v,fun k => one_ne_zero ((element_entry i d (e.trans f.symm)).symm.trans (k s t a b d))⟩

end ClockNetwork.Overlap.Stack
