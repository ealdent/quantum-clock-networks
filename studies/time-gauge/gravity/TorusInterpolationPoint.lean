import TorusInterpolationEnergy

/-! # Pointwise bounds from eight higher L² derivative norms -/
noncomputable section
namespace ADM.Quantum.TorusInterpolation
open TorusSpace TorusSpace.KernelTrace

variable {ι : Type}

private theorem list_bound {A : Word → ℝ} {b : ℝ} (ws : List Word)
    (hm : ∀ w ∈ ws, A w ≤ b) : (ws.map A).sum ≤ ws.length * b := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm _ b]
    exact add_le_add (hm w (by simp)) (ih (fun v hv => hm v (List.mem_cons_of_mem w hv)))

/-- In addition to the original norm, only the high words associated to
the eight subsets of the three spatial directions are needed.
The largest derivative order is 2^n times (js.length + 3). -/
theorem point (n : ℕ) (js : Word) (f : R) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hl : avg (f^2) ≤ B * t^2)
    (hm : ∀ w ∈ words, avg ((Contact.partials (doubled n (w ++ js)) f)^2) ≤ B)
    (x : Point) :
    |eval x (Contact.partials js f)| ≤
      Real.sqrt (traceConstant * (words.length * B)) * t ^ exponent n := by
  have hb : mass (Contact.partials js f) ≤ words.length * (B * (t ^ exponent n)^2) := by
    apply list_bound
    intro w hw
    rw [← join]
    exact energy n (w ++ js) f hB ht hl (hm w hw)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg ht _))
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg traceConstant_pos.le
    (mul_nonneg (Nat.cast_nonneg _) hB)), mul_assoc traceConstant, mul_assoc (words.length : ℝ)]
  exact (point_bound (Contact.partials js f) x).trans
    (mul_le_mul_of_nonneg_left hb traceConstant_pos.le)

theorem max_order (n : ℕ) (js : Word) {w : Word} (hw : w ∈ words) :
    (doubled n (w ++ js)).length ≤ 2^n * (js.length + 3) := by
  have h : w.length ≤ 3 := by
    rw [words_eq] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [doubled_length, List.length_append]
  exact Nat.mul_le_mul_left _ (by omega)

theorem bounded_mean {f : R} {C : ℝ} (hm : ∀ x, |eval x f| ≤ C) :
    avg (f^2) ≤ C^2 := by
  have h : avg (f^2) ≤ avg (C^2 • (1:R)) := by
    apply mean_mono
    intro x
    rw [map_pow, map_smul, map_one, smul_eq_mul, mul_one, ← sq_abs (eval x f)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hm x) _
  simpa only [map_smul, avg_one, smul_eq_mul, mul_one] using h

#print axioms point
#print axioms max_order

end ADM.Quantum.TorusInterpolation
