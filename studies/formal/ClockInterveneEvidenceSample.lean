import Formal.ClockInterveneEvidenceMoments
import Formal.ClockInterveneBank

/-! Four fixed local comparisons give a bounded complex statistic. Its expectation equals a specified entry, even when the two signed answers at each site are biased. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
def alike (w : Pair) : ℝ := if w.1 = w.2 then 1 else 0

def axis (b : Bool) (v : Sheet) : ℝ :=
  (alike (v (b,true)) + alike (v (b,false)) - 1) / 2

def statistic (v : Sheet) : ℂ := ⟨axis false v,axis true v⟩

def estimates (p : Sheet → ℝ) (z : ℂ) :=
  (∑ v, axis false v * p v) = z.re ∧ (∑ v, axis true v * p v) = z.im

theorem bounded (b : Bool) (v : Sheet) : (axis b v)^2 ≤ 1/4 := by
  unfold axis alike
  split_ifs <;> norm_num

variable {H : A → ℝ} {K : B → ℝ} [Fintype A] [Fintype B]

theorem average {ρ : Table (A × B)} (s : State ρ) (T : Bank H K) (i : Pair) :
    ∑ v, alike (v i) * answers T ρ v = read (T i) ρ := by
  let p := fun j => signs ρ (T j).P (T j).Q
  have g : ∀ j, Prob (p j) := fun j => Decision.law s (T j).left (T j).right
  rw [read,extracted]
  change _ = p i (false,false) + p i (true,true)
  rw [← component g i,← component g i,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  change alike (v i) * joint p v = _
  generalize joint p v = a
  generalize v i = u
  rcases u with ⟨x,y⟩
  cases x <;> cases y <;> simp [alike]

theorem coordinate {ρ : Table (A × B)} (s : State ρ) (T : Bank H K) (b : Bool) :
    ∑ v, axis b v * answers T ρ v =
      (read (T (b,true)) ρ + read (T (b,false)) ρ - 1)/2 := by
  rw [← average s,← average s,← (answers_ok T s).total,← sum_add_distrib,← sum_sub_distrib]
  rw [div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => by unfold axis; ring

theorem bank {x y : A × B} (d : x ≠ y) (a : H x.1 = H y.1) (b : K x.2 = K y.2) :
    ∃ T : Bank H K, ∀ {ρ : Table (A × B)}, State ρ → estimates (answers T ρ) (ρ x y) := by
  obtain ⟨R,S,h⟩ := two_tests d a b (z := 1) norm_one
  obtain ⟨U,V,k⟩ := two_tests d a b (z := I) norm_I
  let T : Bank H K := fun i => if i.1 then (if i.2 then U else V) else (if i.2 then R else S)
  refine ⟨T,?_⟩
  intro ρ s
  rw [estimates,coordinate s,coordinate s]
  change (read R ρ + read S ρ - 1)/2 = _ ∧ (read U ρ + read V ρ - 1)/2 = _
  rw [h s,k s]
  simp [Complex.mul_re]
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
