import TorusCanonicalTrialsBound
import Mathlib.Data.Sym.Card

/-! # Finite-record ambiguity

For a fixed record length, even a randomized decoder which uses the
full ordering cannot distinguish arbitrarily many separated alternatives. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trials
open scoped Classical
variable {ι : Type*} {n : ℕ} {p : ι → ℝ} {ε : ℝ}

/-- Forget trial order and retain all occurrences, including repetitions. -/
def table (a : Record ι n) : Sym ι n :=
  ⟨Finset.univ.val.map a,by simp⟩

def tableWeight (p : ι → ℝ) (b : Sym ι n) : ℝ := (b.val.map p).prod

theorem weight_table (p : ι → ℝ) (a : Record ι n) :
    weight p a = tableWeight p (table a) := by
  simp only [weight,tableWeight,table,Finset.prod,Multiset.map_map,Function.comp_def]

variable [Fintype ι]

def fiber (b : Sym ι n) : Finset (Record ι n) := Finset.univ.filter (fun a => table a = b)

/-- On every nonempty histogram class, every i.i.d. law assigns each
ordered record mass at most the reciprocal class size. -/
theorem table_bound (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (b : Sym ι n)
    {a : Record ι n} (ha : a ∈ fiber b) :
    weight p a ≤ 1 / ((fiber b).card:ℝ) := by
  have he (x : Record ι n) (hx : x ∈ fiber b) : weight p x = weight p a := by
    rw [weight_table,weight_table,show table x = b from (Finset.mem_filter.mp hx).2,
      show table a = b from (Finset.mem_filter.mp ha).2]
  have hs := (mass_range hp h1 (fiber b)).2
  rw [mass,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_comm] at hs
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a,ha⟩))).mpr hs

variable {Θ : Type*} [Fintype Θ]

/-- Scores can be the probabilities of the decoder landing in any of a
collection of disjoint sets, conditional on the observed ordered record. -/
theorem successes (P : Θ → ι → ℝ) (hp : ∀ θ i, 0 ≤ P θ i)
    (h1 : ∀ θ, ∑ i, P θ i = 1) (score : Θ → Record ι n → ℝ)
    (hs : ∀ θ a, 0 ≤ score θ a) (hd : ∀ a, ∑ θ, score θ a ≤ 1) :
    ∑ θ, ∑ a : Record ι n, weight (P θ) a * score θ a ≤
      (Nat.choose (Fintype.card ι + n - 1) n : ℝ) := by
  let f (a : Record ι n) := ∑ θ, weight (P θ) a * score θ a
  have hu (b : Sym ι n) : ∑ a ∈ fiber b, f a ≤ 1 := by
    by_cases hb : (fiber b).Nonempty
    · refine (Finset.sum_le_sum (s:=fiber b)
        (g:=fun _ => 1 / ((fiber b).card:ℝ)) (fun a ha => ?_)).trans ?_
      · unfold f
        refine (Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_right
          (table_bound (hp θ) (h1 θ) b ha) (hs θ a)).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (by positivity) (hd a)
      · rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr
          (Finset.card_pos.mpr hb).ne')]
    rw [Finset.not_nonempty_iff_eq_empty.mp hb,Finset.sum_empty]
    exact zero_le_one
  rw [Finset.sum_comm,← Finset.sum_fiberwise Finset.univ (table (ι:=ι) (n:=n)) f]
  refine (Finset.sum_le_sum fun b _ => hu b).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Sym.card_sym_eq_choose]

theorem capacity (P : Θ → ι → ℝ) (hp : ∀ θ i, 0 ≤ P θ i)
    (h1 : ∀ θ, ∑ i, P θ i = 1) (score : Θ → Record ι n → ℝ)
    (hs : ∀ θ a, 0 ≤ score θ a) (hd : ∀ a, ∑ θ, score θ a ≤ 1)
    {q : ℝ} (hq : ∀ θ, q ≤ ∑ a : Record ι n, weight (P θ) a * score θ a) :
    (Fintype.card Θ:ℝ) * q ≤ (Nat.choose (Fintype.card ι + n - 1) n : ℝ) := by
  have h := (Finset.sum_le_sum (s:=Finset.univ) (fun θ _ => hq θ)).trans
    (successes P hp h1 score hs hd)
  rwa [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h

#print axioms table_bound
#print axioms successes
#print axioms capacity
end ADM.Quantum.Osgood.Quadratic.Canonical.Trials
