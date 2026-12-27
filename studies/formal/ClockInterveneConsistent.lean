import Formal.ClockInterveneActivation

/-! The stationary explanations at different batch sizes can agree when a sample is discarded. They generally correlate the copies. The independent-copy promise is physically consequential. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Collective
open scoped Classical
variable {A B C D : Type}
variable {n : ℕ}

def insertFirst (x : A × B) (u : Copies A n × Copies B n) :
    Copies A (n+1) × Copies B (n+1) := (Fin.cons x.1 u.1,Fin.cons x.2 u.2)

def grouped (H : A → ℝ) (K : B → ℝ) (ρ : Table (A × B)) (n : ℕ) :=
  cut (sumLaw (many n H) (many n K)) (power n ρ)

theorem add_first (H : A → ℝ) (K : B → ℝ) (x : A × B) (u : Copies A n × Copies B n) :
    sumLaw (many (n+1) H) (many (n+1) K) (insertFirst x u) =
      sumLaw H K x + sumLaw (many n H) (many n K) u := by
  simp [sumLaw,many,insertFirst,Fin.sum_univ_succ]
  ring

theorem add_pair (ρ : Table (A × B)) (x y : A × B) (u v : Copies A n × Copies B n) :
    power (n+1) ρ (insertFirst x u) (insertFirst y v) = ρ x y * power n ρ u v := by
  simp [power,pack,insertFirst,Fin.prod_univ_succ]

theorem discard_one [Fintype A] [Fintype B] {ρ : Table (A × B)} (s : State ρ)
    (H : A → ℝ) (K : B → ℝ) (u v : Copies A n × Copies B n) :
    (∑ x, grouped H K ρ (n+1) (insertFirst x u) (insertFirst x v)) =
      grouped H K ρ n u v := by
  simp only [grouped,cut,add_first,add_pair,add_right_inj]
  split
  · rw [← sum_mul,show ∑ x, ρ x x = 1 from s.one,one_mul]
  simp

/-- The common dephasing creates a genuine correlation as soon as
one input contains any cross-energy coherence. -/
theorem different [Fintype A] [Fintype B] {ρ : Table (A × B)} (s : State ρ)
    {H : A → ℝ} {K : B → ℝ} (a : ¬ Invariant (sumLaw H K) ρ) :
    grouped H K ρ 2 ≠ power 2 (cut (sumLaw H K) ρ) := by
  unfold Invariant at a
  push Not at a
  obtain ⟨x,y,e,k⟩ := a
  let one (p : A × B) : Copies A 1 × Copies B 1 := (fun _ => p.1,fun _ => p.2)
  have h (p : A × B) :
      sumLaw (many 1 H) (many 1 K) (one p) = sumLaw H K p := by simp [one,sumLaw,many]
  have j : ρ y x ≠ 0 := by rw [entry_symm s.gram y x]; simpa using k
  intro b
  have c := congrFun (congrFun b (insertFirst x (one y))) (insertFirst y (one x))
  change grouped H K ρ (1+1) _ _ = power (1+1) _ _ _ at c
  simp only [grouped,cut,add_first,h,add_pair,add_comm (sumLaw H K x) (sumLaw H K y),
    if_true,if_neg e,zero_mul] at c
  simp [power,pack,one,k,j] at c
end Collective

end ClockNetwork.Intervene.Visibility
