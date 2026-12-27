import Formal.ClockOnsetRule

/-!
No spacing condition is needed. Take arbitrary desired times,
mix translates and compress while retaining the designated masses.
The only growth in the number of labels beyond 745 is additive.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum
variable {a : ℝ}

theorem arbitrary {n : ℕ} [NeZero n] (j : a ≠ 0) (τ : Fin n → ℝ) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A),
      Fintype.card A ≤ 745+n ∧ Function.Injective R.time ∧
      ∀ i, ∃ k, R.time k = τ i ∧ 1/(745*(n:ℝ)) ≤ R.prob k := by
  obtain ⟨Y,f,D,z,_,_,v,q,_⟩ := anchor j
  obtain ⟨A,b,R,l,m,_,g⟩ := thin (Density.mixture D τ) τ
  rw [Fintype.card_fin] at l
  refine ⟨A,b,R,l,m,fun i => ?_⟩
  obtain ⟨p,w⟩ := Density.landing D τ z v q i
  obtain ⟨k,e,h⟩ := g i (i,z) p
  exact ⟨k,e,w.trans h⟩

theorem prescribed (j : a ≠ 0) (S : Finset ℝ) (t : ℝ) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A),
      Fintype.card A ≤ 745+(S.card+1) ∧ Function.Injective R.time ∧
      ∀ s ∈ insert t S, ∃ k, R.time k = s ∧
        1/(745*((S.card:ℝ)+1)) ≤ R.prob k := by
  let V := insert t S
  have p : 0 < Fintype.card V := by
    rw [Fintype.card_coe]
    exact card_pos.mpr (insert_nonempty _ _)
  letI : NeZero (Fintype.card V) := ⟨p.ne'⟩
  let u := Fintype.equivFin V
  have d : Fintype.card V ≤ S.card+1 := (Fintype.card_coe V).trans_le (card_insert_le _ _)
  obtain ⟨A,m,R,b,l,g⟩ := arbitrary j (fun i => (u.symm i).val)
  refine ⟨A,m,R,b.trans (Nat.add_le_add_left d _),l,fun s z => ?_⟩
  obtain ⟨k,v,w⟩ := g (u ⟨s,z⟩)
  rw [Equiv.symm_apply_apply] at v
  refine ⟨k,v,le_trans ?_ w⟩
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (by exact_mod_cast d) (by norm_num))

end ClockNetwork.Onset
