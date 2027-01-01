import WeightProjectionBase

/-! # Locality isolates the count of nonzero-weight atoms

The auxiliary weight on an inactive label is set to one. Its counted
value is zero, so all strictly positive powers in the elimination
identity still agree with iterated metric dilation.
-/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ Wheeler.Poly
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

def counted (a : L) : L := by
  classical
  exact if Active a then a else 0

private def auxiliary (a : L) : ℝ := by
  classical
  exact if h : Active a then h.choose else 1

private theorem auxiliary_ne (a : L) : auxiliary a ≠ 0 := by
  by_cases h : Active a
  · simp only [auxiliary, dif_pos h]
    exact h.choose_spec.1
  · simp only [auxiliary, dif_neg h]
    exact one_ne_zero

theorem zero_integral (z : Q) : region.calculus.value z 0 = 0 := by
  rw [← ofLabel_eval, map_zero]
  rfl

theorem counted_uses {p : Poly L} (hp : Uses (fun a => ∃ c, Eigen a c) p) :
    Uses (fun a => ∃ c, Eigen a c) (Poly.delta counted p) := by
  induction p with
  | lit => trivial
  | atom a =>
    change ∃ c, Eigen (counted a) c
    by_cases h : Active a
    · rw [show counted a = a by simp only [counted, if_pos h]]
      exact hp
    · refine ⟨0,?_⟩
      simp only [Eigen, counted, if_neg h, map_zero, zero_smul]
  | add _ _ ih iq => exact ⟨ih hp.1,iq hp.2⟩
  | mul _ _ ih iq => exact ⟨⟨ih hp.1,hp.2⟩,⟨hp.1,iq hp.2⟩⟩

private theorem count_power {a : L} (ha : ∃ c, Eigen a c) (z : Q) (k : ℕ) :
    auxiliary a ^ (k+1) * region.calculus.value z (counted a) =
      region.calculus.value z (metricDilation.S^[k+1] a) := by
  by_cases h : Active a
  · simp only [auxiliary, dif_pos h, counted, if_pos h]
    exact (h.choose_spec.2.power (k+1) z).symm
  · obtain ⟨c,hc⟩ := ha
    have he : c = 0 := by
      by_contra hn
      exact h ⟨c,hn,hc⟩
    rw [hc.power, he]
    simp only [counted, if_neg h, zero_integral, mul_zero,
      zero_pow (Nat.succ_ne_zero k), zero_mul]

private theorem freeze_count (v : L → ℝ) (p : Poly L) :
    ev v (Poly.delta counted p) = ev v (freeze (v ∘ counted) p) := by
  induction p with
  | lit | atom => rfl
  | add _ _ hf hg | mul _ _ hf hg =>
    simp only [delta_add, delta_mul, ev_add, ev_mul, freeze_add, freeze_mul, hf, hg]

theorem counted_preserves (p : Poly L) (hp : Uses (fun a => ∃ c, Eigen a c) p)
    (h : ∀ z, ev (region.calculus.value z) p = 0) (z : Q) :
    ev (region.calculus.value z) (Poly.delta counted p) = 0 := by
  obtain ⟨l,hl,hw⟩ := (hp.weaken (J := fun a => auxiliary a ≠ 0)
    (fun a _ => auxiliary_ne a)).finite_weights auxiliary
  rw [freeze_count]
  refine eliminate _ auxiliary _ l hl (hw.weaken fun _ e => Or.inr e) ?_
  intro k
  refine (frozen_agree _ ?_).trans (powers_vanish h z k)
  exact hp.weaken (fun _ ha => count_power ha z k)

#print axioms counted_uses
#print axioms counted_preserves
end ADM.Quantum.Weight
