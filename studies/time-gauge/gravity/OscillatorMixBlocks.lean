import OscillatorMixBase

/-! # Recovery of the off-diagonal spectator matrix -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Mix
open TorusSpace Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology NNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2200


private theorem sign (a b : ℂ) (h : ∀ n : ℕ, 0 ≤ (((n:ℂ)+1)*(a+(n:ℂ)*b)).re) :
    0 ≤ b.re := by
  by_contra! hn
  obtain ⟨n,ht⟩ := exists_nat_gt (a.re / -b.re)
  have hu := (div_lt_iff₀ (neg_pos.mpr hn)).mp ht
  have hneg : a.re + (n:ℝ)*b.re < 0 := by linarith
  have hpos := h n
  simp [Complex.mul_re] at hpos
  exact (not_lt.mpr hpos) (mul_neg_of_pos_of_neg (by positivity) hneg)

theorem Valid.blocks {κ : ℝ} {μ : Measure ℝ≥0} (h : Valid κ μ) {ι : Type} [Fintype ι]
    (F G : ℕ → ι → R) (c : ι → ℂ) (a b : ℂ)
    (he : ∀ i j, ∑ k, ∑ l, conj (c k)*c l*kernel κ μ (F i k) (G i k) (F j l) (G j l)
      = if i=j then a else b) : 0 ≤ b.re := by
  apply sign a b
  intro n
  let S := Finset.range (n+1)
  let K (i j : ℕ) (k l : ι) :=
    conj (c k)*c l*kernel κ μ (F i k) (G i k) (F j l) (G j l)
  have row (i : ℕ) (hi : i ∈ S) :
      ∑ k, ∑ j ∈ S, ∑ l, K i j k l = a+(n:ℂ)*b := by
    have e (j : ℕ) : ∑ k, ∑ l, K i j k l = (if i=j then a-b else 0) + b := by
      unfold K
      rw [he]
      split <;> simp
    rw [Finset.sum_comm]
    simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hi,S,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  have H := h (fun x : ℕ × ι => F x.1 x.2) (fun x => G x.1 x.2)
    (S ×ˢ Finset.univ) (fun x => c x.2)
  simp only [Finset.sum_product] at H
  change 0 ≤ (∑ i ∈ S, ∑ k, ∑ j ∈ S, ∑ l, K i j k l).re at H
  rw [Finset.sum_congr rfl row,Finset.sum_const,nsmul_eq_mul] at H
  simpa only [S,Finset.card_range,Nat.cast_add,Nat.cast_one] using H

#print axioms Valid.blocks
end ADM.Quantum.HalfFock.Oscillator.Mix
