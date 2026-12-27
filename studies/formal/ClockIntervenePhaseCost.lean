import Formal.ClockInterveneExactSize

/-! For a visible transition with commensurate clock energies, enough parallel repetitions force the full grid size in hidden dimension. A stationary source of exactly that size fits every answer. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
theorem threshold [NeZero m] :
    capacity m (m-1) = 1 - 1/((m:ℝ)*m) := by
  have u := NeZero.pos m
  have v : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr u.ne'
  unfold capacity
  rw [show m-(m-1) = 1 by omega,Nat.cast_one,one_mul,sub_div,div_self (mul_ne_zero v v)]

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable (J : Laws A B C D) {ρ : Table (A × B)} {τ : Table (C × D)}

def explains (ρ : Table (A × B)) (τ : Table (C × D)) (t : ℝ) (T : Schedule J) (m n k : ℕ) :=
  fits (energySum (Places n) (west J)) (energySum (Places n) (east J)) t
    (energySum (Places n) J.meters) (scheduled J T n) (predicted J ρ τ t T m n) k

theorem grid_cost [NeZero m] (s : State ρ) (u : State τ) {t : ℝ} (h : t ≠ 0)
    (g : periodic J.clocks t m ρ) (T : Schedule J) (n : ℕ)
    (z : let p := predicted J ρ τ t T m n
         1 - 1/((m:ℝ)*m) < score difference p p) (k : ℕ) :
    explains J ρ τ t T m n k ↔ m ≤ k := by
  have a := closed _ _ (Places n) (show periodic (west J + east J) t m ρ from g)
  rw [separate_sum] at a
  have e : law (energySum (Places n) (west J)) (energySum (Places n) (east J))
      (scheduled J T n) (series (Places n) ρ) (series (Places n) τ) t (m := m) =
      predicted J ρ τ t T m n := funext (actual J s u t T n)
  rw [explains,← e]
  apply exact_dimension _ _ _ _ (series_state _ s) (series_state _ u) (scheduled_fixed J T n) h a
  simp only [e,threshold]
  exact z

theorem eventually_exact (s : State ρ) (u : State τ) {x y : Lab A B C D}
    (w : J.transition ρ τ x y) :
    ∃ T : Schedule J, ∀ m : ℕ, 1 < m →
      let t := step m (gap J x y)
      periodic J.clocks t m ρ →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (1 - 1/((m:ℝ)*m) < score difference (predicted J ρ τ t T m n)
          (predicted J ρ τ t T m n)) ∧
        ∀ k : ℕ, explains J ρ τ t T m n k ↔ m ≤ k := by
  obtain ⟨T,e⟩ := resolves J s u w
  refine ⟨T,?_⟩
  intro m l t p
  have d : 0 < m := by omega
  letI : NeZero m := ⟨d.ne'⟩
  have y₀ : gap J x y ≠ 0 := sub_ne_zero.mpr w.2.1
  have b : t ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by positivity) y₀)
  have j (q : Question m) := answers_ok T (normalized J s u t q)
  obtain ⟨r,h,z,g⟩ := uniform (p := roundLaw J ρ τ t T) j (e m)
  obtain ⟨n₀,v,a⟩ := repeat_enough h z (by positivity : 0 < 1/((m:ℝ)*m)) (m-1)
  refine ⟨n₀,v,?_⟩
  intro n f
  have q := reliability j h g rival_count n (v.trans_le f)
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h z.le f)
    (Nat.cast_nonneg (α := ℝ) (m-1))
  have result := lt_of_lt_of_le (sub_lt_sub_left (lt_of_le_of_lt c a) 1) q
  exact ⟨result,grid_cost J s u b p T n result⟩
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
