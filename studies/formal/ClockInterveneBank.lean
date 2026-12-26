import Formal.ClockInterveneCircle

/-! Four preassigned pairs of binary comparisons recover one complex transition. These comparison settings stay fixed while the private commands vary. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {H : A → ℝ} {K : B → ℝ}

structure Test (H : A → ℝ) (K : B → ℝ) where
  P : Table A
  Q : Table B
  left : Available H P
  right : Available K Q

abbrev Bank (H : A → ℝ) (K : B → ℝ) := Pair → Test H K
abbrev Sheet := Pair → Pair

variable [Fintype A] [Fintype B]

def read (R : Test H K) (ρ : Table (A × B)) := agree ρ R.P R.Q

theorem two_tests {x y : A × B} (d : x ≠ y) (a : H x.1 = H y.1)
    (b : K x.2 = K y.2) {z : ℂ} (k : ‖z‖ = 1) :
    ∃ R S : Test H K, ∀ {ρ : Table (A × B)}, State ρ →
      read R ρ + read S ρ = 1 + 2*(ρ x y * conj z).re := by
  rcases x with ⟨p,r⟩
  rcases y with ⟨q,t⟩
  change H p = H q at a
  change K r = K t at b
  by_cases l : p = q
  · subst q
    have j : r ≠ t := fun h => d (by rw [h])
    let R : Test H K := ⟨_,_,single_available H p,probe_available b j k⟩
    refine ⟨R,R,?_⟩
    intro ρ s
    simp only [read,R,first_conditional s]
    ring
  by_cases j : r = t
  · subst t
    let R : Test H K := ⟨_,_,probe_available a l k,single_available K r⟩
    refine ⟨R,R,?_⟩
    intro ρ s
    simp only [read,R,second_conditional s]
    ring
  refine ⟨⟨_,_,probe_available a l k,probe_available b j norm_one⟩,
    ⟨_,_,probe_available a l (show ‖z*I‖ = 1 by simp [k]),
      probe_available b j (show ‖-I‖ = 1 by simp)⟩,?_⟩
  exact fun s => cancel s p q r t z

def answers (T : Bank H K) (ρ : Table (A × B)) := joint (fun i => signs ρ (T i).P (T i).Q)

theorem answers_ok (T : Bank H K) {ρ : Table (A × B)} (s : State ρ) :
    Prob (answers T ρ) := joint_valid (f := fun i => signs ρ (T i).P (T i).Q)
      fun i => law s (T i).left (T i).right

theorem same_answers {T : Bank H K} {ρ σ : Table (A × B)} (s : State ρ) (u : State σ)
    (h : answers T ρ = answers T σ) (i : Pair) : read (T i) ρ = read (T i) σ := by
  have e : signs ρ (T i).P (T i).Q = signs σ (T i).P (T i).Q := by
    by_contra z
    exact joint_ne (f := fun j => signs ρ (T j).P (T j).Q)
      (g := fun j => signs σ (T j).P (T j).Q)
      (fun j => law s (T j).left (T j).right)
      (fun j => law u (T j).left (T j).right) z h
  rw [read,read,extracted,extracted,e]

theorem fixed_tests {x y : A × B} (d : x ≠ y) (a : H x.1 = H y.1)
    (b : K x.2 = K y.2) :
    ∃ T : Bank H K, ∀ {ρ σ : Table (A × B)}, State ρ → State σ →
      answers T ρ = answers T σ → ρ x y = σ x y := by
  obtain ⟨R,S,h⟩ := two_tests d a b (z := 1) norm_one
  obtain ⟨U,V,k⟩ := two_tests d a b (z := I) norm_I
  let T : Bank H K := fun i => if i.1 then (if i.2 then U else V) else (if i.2 then R else S)
  refine ⟨T,?_⟩
  intro ρ σ s u e
  have a₁ : read R ρ = read R σ := same_answers s u e (false,true)
  have a₂ : read S ρ = read S σ := same_answers s u e (false,false)
  have a₃ : read U ρ = read U σ := same_answers s u e (true,true)
  have a₄ : read V ρ = read V σ := same_answers s u e (true,false)
  have v := (h s).symm.trans ((congrArg₂ (·+·) a₁ a₂).trans (h u))
  have w := (k s).symm.trans ((congrArg₂ (·+·) a₃ a₄).trans (k u))
  simp [mul_re] at v w
  exact Complex.ext (by linarith) (by linarith)
end Decision

end ClockNetwork.Intervene.Visibility
