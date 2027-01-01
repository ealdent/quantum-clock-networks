import KernelTraceMean

/-! # Dyadic L² interpolation by repeated periodic integration by parts

Moving a word of derivatives to the other factor in the mean reverses
its order. No commutation assumption or Fourier expansion is needed.
-/
noncomputable section
namespace ADM.Quantum.TorusInterpolation
open TorusSpace TorusSpace.KernelTrace

variable {ι : Type}

theorem join (js ks : Word) (f : R) :
    Contact.partials (js ++ ks) f = Contact.partials js (Contact.partials ks f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change chart.d j (Contact.partials (js ++ ks) f) =
      chart.d j (Contact.partials js (Contact.partials ks f))
    rw [ih]

theorem transfer (js : Word) (f g : R) :
    avg (Contact.partials js f * g)^2 = avg (f * Contact.partials js.reverse g)^2 := by
  induction js generalizing g with
  | nil => rfl
  | cons j js ih =>
    have he := stokes j (Contact.partials js f * g)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add] at he
    change avg (chart.d j (Contact.partials js f) * g)^2 = _
    rw [mul_comm _ g, eq_neg_of_add_eq_zero_right he, neg_sq, ih, List.reverse_cons, join]
    rfl

theorem square_bound (js : Word) (f : R) :
    avg ((Contact.partials js f)^2)^2 ≤
      avg (f^2) * avg ((Contact.partials (js.reverse ++ js) f)^2) := by
  rw [pow_two (Contact.partials js f), transfer js, join]
  exact cauchy _ _

/-- One high word controls a given derivative at depth n. -/
def doubled : ℕ → Word → Word
  | 0, js => js
  | n+1, js => doubled n (js.reverse ++ js)

theorem doubled_length (n : ℕ) (js : Word) :
    (doubled n js).length = 2^n * js.length := by
  induction n generalizing js with
  | zero => simp [doubled]
  | succ n ih =>
    rw [doubled,ih,List.length_append,List.length_reverse,pow_succ]
    ring

def exponent (n : ℕ) : ℝ := 1 - (1/2:ℝ)^n

theorem exponent_nonneg (n : ℕ) : 0 ≤ exponent n :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

theorem step {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (t ^ exponent (n+1))^2 = t * t ^ exponent n := by
  rw [pow_two, ← Real.rpow_add_of_nonneg ht (exponent_nonneg _) (exponent_nonneg _),
    show exponent (n+1) + exponent (n+1) = 1 + exponent n by
      unfold exponent
      rw [pow_succ]
      ring, Real.rpow_add_of_nonneg ht zero_le_one (exponent_nonneg _), Real.rpow_one]

/-- The bound uses just the original L² norm and the L² norm of a
specific derivative of order 2^n times the target derivative order. -/
theorem energy (n : ℕ) (js : Word) (f : R) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hl : avg (f^2) ≤ B * t^2) (hm : avg ((Contact.partials (doubled n js) f)^2) ≤ B) :
    avg ((Contact.partials js f)^2) ≤ B * (t ^ exponent n)^2 := by
  induction n generalizing js with
  | zero => simpa only [doubled, exponent, pow_zero, sub_self, Real.rpow_zero, one_pow, mul_one] using hm
  | succ n ih =>
    refine le_of_sq_le_sq ((square_bound js f).trans ?_) (mul_nonneg hB (sq_nonneg _))
    calc
      _ ≤ B * t^2 * (B * (t ^ exponent n)^2) :=
        mul_le_mul hl (ih (js.reverse ++ js) hm) (avg_sq_nonneg _) (mul_nonneg hB (sq_nonneg _))
      _ = _ := by rw [step ht]; ring

#print axioms transfer
#print axioms energy

end ADM.Quantum.TorusInterpolation
