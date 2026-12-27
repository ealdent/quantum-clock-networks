import Formal.ClockInterveneReliable

/-! A pair of independent uniform settings. A device that only senses their difference can pass for at most one question at each difference, on average. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
abbrev Question (m : ℕ) := Fin m × Fin m
variable {m : ℕ}

def difference (q : Question m) : Fin (m+m-1) :=
  ⟨q.1.val + (m - 1 - q.2.val),by omega⟩

theorem same_difference {q w : Question m} :
    difference q = difference w ↔ q.1.val + w.2.val = w.1.val + q.2.val := by
  rw [Fin.ext_iff]
  simp only [difference]
  omega

theorem first_ne {q w : Question m} (d : difference q = difference w) (h : q ≠ w) :
    q.1.val ≠ w.1.val := by
  intro z
  apply h
  exact Prod.ext (Fin.ext z) (Fin.ext (by have := same_difference.mp d; omega))

theorem rival_in {I L : Type} [Fintype I] {key : I → L} {i j : I}
    (h : j ∈ rivals key i) : j ≠ i ∧ key j = key i := (mem_filter.mp h).2

theorem rival_count (q : Question m) : (rivals difference q).card ≤ m-1 := by
  let choices := univ.erase q.1
  have c : choices.card = m-1 := by simp [choices]
  rw [← c]
  apply card_le_card_of_injOn Prod.fst
  · intro w t
    obtain ⟨h,d⟩ := (rival_in t)
    exact mem_erase.mpr ⟨fun z => first_ne d h (congrArg Fin.val z),mem_univ _⟩
  intro w s u t z
  by_contra f
  exact first_ne ((rival_in s).2.trans (rival_in t).2.symm) f (congrArg Fin.val z)

def ceiling (m : ℕ) : ℝ := ((m+m-1 : ℕ) : ℝ) / ((m : ℝ)*m)

theorem limit (ε : ℝ) (e : 0 < ε) :
    ∃ m : ℕ, 1 < m ∧ ceiling m < ε := by
  obtain ⟨m,h⟩ := exists_nat_gt (max 1 (2/ε))
  obtain ⟨a,b⟩ := max_lt_iff.mp h
  have r : 1 < m := by exact_mod_cast a
  refine ⟨m,r,?_⟩
  have g : 0 < (m : ℝ) := by linarith
  rw [ceiling,div_lt_iff₀ (mul_pos g g)]
  have t : ((m+m-1 : ℕ) : ℝ) ≤ m + (m : ℝ) := by exact_mod_cast Nat.sub_le (m+m) 1
  have l := mul_lt_mul_of_pos_right ((div_lt_iff₀ e).mp b) g
  linarith

theorem bounded {O : Type} [Fintype O] (p f : Question m → O → ℝ)
    (s : ∀ i, Prob (f i)) (d : ∀ i j, difference i = difference j → f i = f j) :
    score difference p f ≤ ceiling m := by
  simpa only [Question,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,ceiling] using
    grouped difference p f s d
end Decision

end ClockNetwork.Intervene.Visibility
