import Formal.ClockInterveneUnseen
import Formal.ClockInterveneAmplify

/-! Reject all stationary explanations with any specified finite bound on the number of uncontrolled energies. Neither the energies nor their multiplicities have to be known. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
theorem resource {m k : ℕ} (n : 0 < m) {p : ℝ} (z : p ≤ capacity m k) :
    (m:ℝ)*(1 - Real.sqrt (1-p)) ≤ k := by
  have a : (0:ℝ) < m := by exact_mod_cast n
  by_cases b : m ≤ k
  · calc
      _ ≤ (m:ℝ)*1 := mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) a.le
      _ ≤ _ := by simpa using b
  have e := le_of_not_ge b
  rw [capacity,Nat.cast_sub e,le_div_iff₀ (mul_pos a a)] at z
  have w : ((m-k : ℝ) / m)^2 ≤ 1-p := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith
  have h := (div_le_iff₀ a).mp (Real.le_sqrt_of_sq_le w)
  linarith

theorem uniform_limit (k : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ m : ℕ, 1 < m ∧ ∀ j : ℕ, j ≤ k → capacity m j < ε := by
  obtain ⟨m,h⟩ := exists_nat_gt (max (max 1 (k:ℝ)) (2*k/ε))
  obtain ⟨a,b⟩ := max_lt_iff.mp h
  obtain ⟨a,c⟩ := max_lt_iff.mp a
  refine ⟨m,by exact_mod_cast a,?_⟩
  intro j l
  have f : 0 < (m:ℝ) := by linarith
  have u : (j:ℝ) ≤ k := by exact_mod_cast l
  have v : j ≤ m := by exact_mod_cast u.trans c.le
  rw [capacity,Nat.cast_sub v,div_lt_iff₀ (mul_pos f f)]
  linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ e).mp b) f,
    mul_le_mul_of_nonneg_right u f.le,sq_nonneg (j:ℝ)]

/-- Even if the outside and the detector are redesigned at each batch
size, any fixed upper bound on the number of distinct outside phases
can be defeated. A joint detector need not conserve energy or be local. -/
theorem bounded_outside [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (J : Laws A B C D) {ρ : Table (A × B)} {τ : Table (C × D)}
    (s : State ρ) (u : State τ) (w : J.active ρ τ) (k : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ (m n : ℕ) (t : ℝ) (T : Schedule J), 1 < m ∧ 0 < n ∧
      let model := predicted J ρ τ t T m n
      1 - ε < score difference model model ∧
      ∀ {X Y L : Type} [Fintype X] [Fintype Y] [Fintype L],
      ∀ (H K : X → ℝ) (E : Y → ℝ) (r : Table (X × Y)) (label : Y → L),
      State r → Invariant (sumLaw (fun x => H x + K x) E) r →
      sameWave E t label → Fintype.card L ≤ k →
      ∀ F : Detector (X × Y) (Fin n → Sheet),
      score difference model (fun q => F.output (expose H K t r q)) < ε := by
  obtain ⟨T,Δ,_,v⟩ := exponential J s u w
  obtain ⟨m,h,c⟩ := uniform_limit k e
  obtain ⟨r,a,b,l⟩ := v m (by omega)
  obtain ⟨n,g,y⟩ := repeat_enough a b e (m-1)
  refine ⟨m,n,step m Δ,T,h,g,lt_of_lt_of_le (sub_lt_sub_left y 1) (l n g),?_⟩
  intro X Y L _ _ _ H K E z f S A U Z F
  exact lt_of_le_of_lt (hidden_cap H K E _ S A U F _) (c _ Z)

theorem eight : capacity 8 7 = 63/64 ∧ capacity 8 1 = 15/64 := by
  norm_num [capacity]
end Decision

end ClockNetwork.Intervene.Visibility
