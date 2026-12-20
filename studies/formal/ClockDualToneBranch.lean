import Formal.ClockDualToneAffinity

/-!
Branching into two continuation experiments can reduce
the affinity by at most the factor supplied by the new
question. This holds also when the continuations differ.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}
variable {n : ℕ}
variable {a b A B c D : ℝ} {z : ℝ}

theorem together {x y z w : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ z) (d : 0 ≤ w) :
    √x*√z + √y*√w ≤ √(x+y)*√(z+w) := by
  apply le_of_sq_le_sq _ (by positivity)
  have l := sq_nonneg (√x*√w-√y*√z)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt a,sq_sqrt b,sq_sqrt c,sq_sqrt d] at l
  rw [mul_pow,sq_sqrt (add_nonneg a b),sq_sqrt (add_nonneg c d),add_sq,
    mul_pow,mul_pow,sq_sqrt a,sq_sqrt b,sq_sqrt c,sq_sqrt d]
  linarith

theorem branch (h : a ∈ Set.Icc (0:ℝ) 1) (k : b ∈ Set.Icc (0:ℝ) 1)
    (s : A ∈ Set.Icc (0:ℝ) 1) (t : B ∈ Set.Icc (0:ℝ) 1)
    (m : c ∈ Set.Icc (0:ℝ) 1) (n : D ∈ Set.Icc (0:ℝ) 1)
    (l : z ≤ affinity A B) (u : z ≤ affinity c D) :
    affinity a b * z ≤ affinity (a*A+(1-a)*c) (b*B+(1-b)*D) := by
  have w := sub_nonneg.mpr h.2
  have v := sub_nonneg.mpr k.2
  rw [affinity,add_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ √a*√b))
    (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ √(1-a)*√(1-b)))).trans
  rw [affinity,affinity,affinity,show 1-(a*A+(1-a)*c) = a*(1-A)+(1-a)*(1-c) by ring,
    show 1-(b*B+(1-b)*D) = b*(1-B)+(1-b)*(1-D) by ring]
  apply le_trans _ (add_le_add
    (together (mul_nonneg h.1 s.1) (mul_nonneg w m.1)
      (mul_nonneg k.1 t.1) (mul_nonneg v n.1))
    (together (mul_nonneg h.1 (sub_nonneg.mpr s.2)) (mul_nonneg w (sub_nonneg.mpr m.2))
      (mul_nonneg k.1 (sub_nonneg.mpr t.2)) (mul_nonneg v (sub_nonneg.mpr n.2))))
  simp only [sqrt_mul h.1,sqrt_mul k.1,sqrt_mul v,sqrt_mul w]
  exact le_of_eq (by ring)

theorem self (h : a ∈ Set.Icc (0:ℝ) 1) : affinity a a = 1 := by
  rw [affinity,← sq,← sq,sq_sqrt h.1,sq_sqrt (sub_nonneg.mpr h.2)]
  ring

end ClockNetwork.DualTone
