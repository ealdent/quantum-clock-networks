import Formal.ClockCloningColumnPair

/-!
Any coherent mixture of the two allowed shifts pays a strictly positive penalty. At the one-operator optimum just one shift survives.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Single
open Unique Operational

variable {F : Unit → Matrix3 d}

theorem inequality (h : 0 ≤ a) (e : Line F a) (g : Contractive F)
    (v : center d ≠ upper d) :
    total F a * (total F a * width d a) +
      2 * x F a false * x F a true * (shared d a - tie d a) ≤ total F a := by
  have t := g (superpose (upper d) (center d) (c F a false) (c F a true))
  rw [Fintype.sum_unique,test_weight (Ne.symm v),test_norm,inner h e v,phase_cancel,
    (middle h e v).1,(middle h e v).2] at t
  unfold x at t ⊢
  have z := both_shifts h e v
  unfold x at z
  simp only [z] at t ⊢
  linear_combination t

theorem upper_bound (h : 0 ≤ a) (e : Line F a) (g : Contractive F) :
    total F a * width d a ≤ 1 := by
  by_cases n : center d = upper d
  · have u := combined h e
    rw [odd_width n,n] at u
    have v : load F (upper d) ≤ 1 := columns F g _
    unfold total
    linarith
  have t := inequality h e g n
  have w := both_shifts h e n
  have x0 : 0 ≤ x F a false := Complex.normSq_nonneg _
  have x1 : 0 ≤ x F a true := Complex.normSq_nonneg _
  by_cases z : total F a = 0
  · simp [z]
  have p : 0 < total F a := lt_of_le_of_ne (w.ge.trans' (add_nonneg x0 x1)) (Ne.symm z)
  have k := sub_pos.mpr (extra h n)
  apply le_of_mul_le_mul_left _ p
  rw [mul_one]
  apply le_trans _ t
  exact le_add_of_nonneg_right (by positivity)

theorem pure (h : 0 ≤ a) (e : Line F a) (g : Contractive F)
    (v : center d ≠ upper d) (p : 1 ≤ total F a * width d a) :
    c F a false = 0 ∨ c F a true = 0 := by
  by_contra! m
  have k (b : Bool) (t : c F a b ≠ 0) : 0 < x F a b :=
    Complex.normSq_pos.mpr t
  have r := k false m.1
  have s := k true m.2
  have w := sub_pos.mpr (extra h v)
  have u : total F a ≤ total F a * (total F a * width d a) := by
    apply le_mul_of_one_le_right _ p
    rw [both_shifts h e v]
    positivity
  exact (not_lt_of_ge (inequality h e g v)) (lt_add_of_le_of_pos u (by positivity))

end Single

end ClockNetwork.Cloning
