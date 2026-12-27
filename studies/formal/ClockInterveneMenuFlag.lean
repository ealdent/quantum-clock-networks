import Formal.ClockInterveneMenuOrigin

/-! Where is the record of a shared draw? Conditioning on an invariant effect on a stationary input leaves the remaining system stationary. Keeping the seed inside under a classical record law is a stronger promise than stationarity of the average. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable [Fintype A] [Fintype B] {J : Type}

def given (R : Table (A × B)) (F : Table B) : Table A :=
  fun x y => ∑ i, ∑ j, R (x,i) (y,j) * F j i

omit [Fintype A] in
theorem conditional {H : A → ℝ} {K : B → ℝ} {R : Table (A × B)} {F : Table B}
    (h : Invariant (sumLaw H K) R) (a : Invariant K F) :
    Invariant H (given R F) := by
  intro x y e
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases k : K j = K i
  · rw [h (x,i) (y,j) (by simpa only [sumLaw,k,ne_eq,add_left_inj] using e),zero_mul]
  rw [a j i k,mul_zero]

omit [Fintype A] in
theorem branches {H : A → ℝ} {K : B → ℝ} {R : Table (A × B)}
    {f : Policy (A × B) O} (h : Invariant (sumLaw H K) R)
    (p : ∀ pre o, Respects (sumLaw H K) (f pre o)) (path : List O)
    {F : Table B} (a : Invariant K F) :
    Invariant H (given (route f [] R path) F) :=
  conditional (all_records_fixed f p h path) a

def flagged (p : J → ℝ) (σ : J → Table A) (x y : J × A) :=
  if x.1 = y.1 then (p x.1:ℂ) * σ x.1 x.2 y.2 else 0

omit [Fintype A] in
theorem sectors (G : J → ℝ) (H : A → ℝ) (p : J → ℝ) (σ : J → Table A) :
    Invariant (sumLaw G H) (flagged p σ) ↔ ∀ j, p j ≠ 0 → Invariant H (σ j) := by
  constructor
  · intro h j e x y n
    have w := h (j,x) (j,y) (by simpa [sumLaw] using n)
    simpa [flagged,e] using w
  rintro h ⟨j,x⟩ ⟨k,y⟩ ne
  by_cases v : j = k
  · subst k
    by_cases n : p j = 0
    · simp [flagged,n]
    simp [flagged,h j n x y (by simpa [sumLaw] using ne)]
  simp [flagged,v]

theorem stationary_pair {H : A → ℝ} {K : B → ℝ} {ρ : Table A} {τ : Table B}
    (r : State ρ) (s : State τ) (h : Invariant (sumLaw H K) (tensor ρ τ)) :
    Invariant H ρ ∧ Invariant K τ := by
  have l : left (tensor ρ τ) = ρ := by
    funext i j
    simp only [left,tensor,withProgram,← mul_sum,show ∑ i, τ i i = 1 from s.one,mul_one]
  have u : right (tensor ρ τ) = τ := by
    funext i j
    simp only [right,tensor,withProgram,← sum_mul,show ∑ i, ρ i i = 1 from r.one,one_mul]
  exact ⟨l ▸ left_fixed h,u ▸ right_fixed h⟩

/-- A classical flag kept in the energy audit cannot serve as a secret
phase for two factorized suppliers. The conclusion even holds within
each nonempty branch, without averaging different flags together. -/
theorem exposed {H : A → ℝ} {K : B → ℝ} {G : J → ℝ}
    {ρ : J → Table A} {τ : J → Table B} (r : ∀ j, State (ρ j)) (s : ∀ j, State (τ j))
    {p : J → ℝ} (h : Invariant (sumLaw G (sumLaw H K))
      (flagged p (fun j => tensor (ρ j) (τ j)))) (j : J) (a : p j ≠ 0) :
    Invariant H (ρ j) ∧ Invariant K (τ j) :=
  stationary_pair (r j) (s j) ((sectors _ _ _ _).mp h j a)
end Menu

end ClockNetwork.Intervene.Visibility
