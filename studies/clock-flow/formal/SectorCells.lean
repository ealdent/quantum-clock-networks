import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic

/-! A sector spanned by a subset of a product basis. Which operations
on the first party preserve the sector for all input amplitudes? -/
noncomputable section
namespace ClockFlow.Cells
open Finset
open scoped ComplexConjugate
variable {A B L : Type*} [Fintype A] [DecidableEq A] [Fintype L]

abbrev Local (A : Type*) := Matrix A A ℂ

def Includes (F : A → B → Prop) (i j : A) := ∀ b, F i b → F j b

def Allowed (F : A → B → Prop) (ψ : A → B → ℂ) := ∀ i b, ¬ F i b → ψ i b = 0

def act (K : Local A) (ψ : A → B → ℂ) (j : A) (b : B) := ∑ i, K j i * ψ i b

def Legal (F : A → B → Prop) (K : Local A) :=
  ∀ ψ, Allowed F ψ → Allowed F (act K ψ)

def LegalAll (F : A → B → Prop) (K : L → Local A) := ∀ u, Legal F (K u)

def Complete (K : L → Local A) :=
  ∀ i j, ∑ u, ∑ a, conj (K u a i)*K u a j = if i=j then 1 else 0

def prob (K : L → Local A) (j i : A) := ∑ u, ‖K u j i‖^2

theorem legal_iff (F : A → B → Prop) (K : Local A) :
    Legal F K ↔ ∀ j i, K j i ≠ 0 → Includes F i j := by
  classical
  constructor
  · intro h j i nz b v
    let ψ := fun a c => if i=a ∧ b=c then (1:ℂ) else 0
    have g : Allowed F ψ := by
      intro a c n
      apply if_neg
      rintro ⟨rfl,rfl⟩
      exact n v
    by_contra t
    exact nz (by simpa [act,ψ] using h ψ g j b t)
  intro h ψ w j b bad
  refine sum_eq_zero fun i _ => ?_
  by_cases e : K j i=0
  · rw [e,zero_mul]
  rw [w i b (fun a => bad (h j i e b a)),mul_zero]

omit [Fintype A] [DecidableEq A] in
theorem nonneg (K : L → Local A) (j i : A) : 0 ≤ prob K j i :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype A] [DecidableEq A] in
theorem positive (K : L → Local A) (j i : A) : 0 < prob K j i ↔ ∃ u, K u j i ≠ 0 := by
  constructor
  · intro p
    by_contra! h
    simp [prob,h] at p
  rintro ⟨u,h⟩
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨u,mem_univ _,pow_pos (norm_pos_iff.mpr h) _⟩

omit [DecidableEq A] in
theorem lawful (F : A → B → Prop) (K : L → Local A) :
    LegalAll F K ↔ ∀ j i, 0 < prob K j i → Includes F i j := by
  classical
  constructor
  · intro h j i p
    obtain ⟨u,z⟩ := (positive K j i).mp p
    exact (legal_iff F _).mp (h u) j i z
  intro h u
  exact (legal_iff F _).mpr fun j i z => h j i ((positive _ _ _).mpr ⟨u,z⟩)

theorem stochastic {K : L → Local A} (h : Complete K) (i : A) : ∑ j, prob K j i = 1 := by
  apply Complex.ofReal_injective
  have e := h i i
  rw [if_pos rfl,sum_comm] at e
  simpa only [prob,Complex.ofReal_sum,Complex.ofReal_one,Complex.normSq_eq_norm_sq,
    mul_comm (conj _),Complex.mul_conj] using e

def reset (f : A → A) (u : A) : Local A :=
  Matrix.of fun j i => if u=i ∧ f i=j then 1 else 0

theorem channel (f : A → A) : Complete (reset f) := by
  intro i j
  by_cases e : i=j
  · subst j
    rw [sum_eq_single i]
    · simp [reset,apply_ite conj]
    · intro u _ z; simp [reset,z]
    · simp
  simp only [reset,Matrix.of_apply,if_neg e]
  refine sum_eq_zero fun u _ => sum_eq_zero fun a _ => ?_
  split_ifs with h g <;> first | exact (e (h.1.symm.trans g.1)).elim | simp

theorem prepared (f : A → A) (j i : A) :
    prob (reset f) j i = if f i=j then 1 else 0 := by
  by_cases e : f i=j
  · simp [prob,reset,e,apply_ite norm,ite_pow]
  simp [prob,reset,e]

theorem possible (F : A → B → Prop) (i j : A) :
    Includes F i j ↔ ∃ K : A → Local A, LegalAll F K ∧ Complete K ∧ prob K j i = 1 := by
  constructor
  · intro h
    let f := fun a => if a=i then j else a
    refine ⟨reset f,(lawful F _).mpr ?_,channel f,by simp [prepared,f]⟩
    intro a b v
    rw [prepared] at v
    split_ifs at v with e
    · subst a
      by_cases g : b=i
      · simpa [f,g] using h
      simp [f,g,Includes]
    exact v.false.elim
  rintro ⟨K,w,_,k⟩
  exact (lawful F K).mp w j i (by rw [k]; norm_num)

end ClockFlow.Cells
