import Formal.ClockOverlapExchange

/-! Compute both observable means from two matrix entries per row.
The off-diagonal entry compares a pair with the exchanged pair. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident ComplexConjugate Finset
variable {n : ℕ} {i j : Fin n} {f : Word n → ℂ}

def contrast (i j : Fin n) (z : Word n × Word n) : ℝ :=
  (if agree i j z.1 z.2 then 1 else 0) - (if agree i j z.2 z.1 then 1 else 0)

theorem odd (i j : Fin n) : Odd (contrast i j) := by
  intro z
  simp [contrast]

theorem signs (ne : i ≠ j) (x : Word n) :
    contrast i j (x,lift (quarter i j) x) = 1 ∧
    contrast i j (x,(lift (quarter i j)).symm x) = -1 := by
  simp [contrast,(positive ne x).1,(positive ne x).2,(negative ne x).1,(negative ne x).2]

abbrev wave (i j : Fin n) (f : Word n → ℂ) (p : ℝ) :=
  superpose (graph f (quarter i j)) p

theorem entries (ne : i ≠ j) (k : (device n).Fit f) (p : ℝ) (x : Word n) :
    let u := wave i j f p
    let a := lift (quarter i j) x
    let b := (lift (quarter i j)).symm x
    u (x,a) = Real.sqrt p * f x ∧ u (a,x) = Complex.I * Real.sqrt (1-p) * f x ∧
    u (x,b) = Complex.I * Real.sqrt (1-p) * f x ∧ u (b,x) = Real.sqrt p * f x := by
  have l (y : Word n) := swapped k (quarter i j) x y
  have t := separate ne x
  simp only [wave,superpose,Prod.swap_prod_mk,l]
  simp [graph,t,Ne.symm t]

theorem sum_two (ne : i ≠ j) (k : (device n).Fit f) (p : ℝ) (x : Word n)
    (g : Word n → ℂ) (t : ∀ y, wave i j f p (x,y) = 0 → g y = 0) :
    (∑ y, g y) = g (lift (quarter i j) x) + g ((lift (quarter i j)).symm x) := by
  classical
  rw [← sum_pair (separate ne x)]
  symm
  apply sum_subset (subset_univ _)
  intro y _ missed
  simp only [mem_insert,mem_singleton,not_or] at missed
  apply t
  rw [wave,superpose,Prod.swap_prod_mk,swapped k _ x y]
  simp [graph,Ne.symm missed.1,Ne.symm missed.2]

theorem expectation (ne : i ≠ j) (k : (device n).Fit f) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    mean (Z (contrast i j)) (wave i j f p) = (2 * (p:ℂ) - 1) * Law.mass f ∧
    mean (Y (contrast i j)) (wave i j f p) =
      (2 * (Real.sqrt p : ℂ) * Real.sqrt (1-p)) * Law.mass f := by
  rw [diagonal_mean,exchange_mean,← Law.norm,Law.inner,Fintype.sum_prod_type,
    Fintype.sum_prod_type,mul_sum,mul_sum]
  constructor
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_two ne k p x _ (by intro y t; simp [entry,t])]
    obtain ⟨a,_,c,_⟩ := entries ne k p x
    simp only [entry,a,c,(signs ne x).1,(signs ne x).2,map_mul,Complex.conj_I,
      Complex.conj_ofReal,Complex.ofReal_neg,Complex.ofReal_one]
    have l : (Real.sqrt p : ℂ)^2 = p := by rw [← Complex.ofReal_pow,Real.sq_sqrt lo]
    have r : (Real.sqrt (1-p) : ℂ)^2 = 1-p := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr hi)]; simp
    linear_combination (conj (f x) * f x) * (l - r) +
      (conj (f x) * f x) * (Real.sqrt (1-p) : ℂ)^2 * Complex.I_sq
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_two ne k p x _ (by intro y t; simp [entry,t])]
    obtain ⟨a,b,c,d⟩ := entries ne k p x
    simp only [entry,Prod.swap_prod_mk,a,b,c,d,(signs ne x).1,(signs ne x).2,map_mul,
      Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg,Complex.ofReal_one]
    linear_combination -2 * (conj (f x) * f x) * (Real.sqrt p : ℂ) *
      (Real.sqrt (1-p) : ℂ) * Complex.I_sq

end ClockNetwork.Overlap.Pair
